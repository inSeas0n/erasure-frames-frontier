"""Zero-toolkit NVRTC 13.0 + nvcuda.dll ctypes wrapper for sm_89 CUDA smooth-min L-BFGS.

Follows Windows RTX 4070 Ti SUPER (sm_89) NVRTC invariants:
  - Prepends Ollama cuda_v13 directory via SetDllDirectoryA + preloads nvrtc-builtins64_130.dll
  - Compiles with --gpu-architecture=sm_89 (no -O3, no --use_fast_math)
  - Passes ctypes.addressof(arg) pointers to cuLaunchKernel (never byref)
  - Keeps total VRAM footprint < 32 MiB even at B = 4096 restarts.
"""

from __future__ import annotations

import ctypes
import os
from pathlib import Path
from typing import Any

import numpy as np

from erasure_frames.core import all_subsets, normalize_cols

CUdevice = ctypes.c_int
CUcontext = ctypes.c_void_p
CUmodule = ctypes.c_void_p
CUfunction = ctypes.c_void_p
CUstream = ctypes.c_void_p
CUdeviceptr = ctypes.c_uint64
nvrtcProgram = ctypes.c_void_p


def _default_cu_path() -> Path:
    return Path(__file__).resolve().parents[2] / "cuda" / "erasure_frames_sm89.cu"


def _locate_nvrtc_dir() -> Path:
    env_dir = os.environ.get("NVRTC_DIR")
    if env_dir:
        p = Path(env_dir)
        if (p / "nvrtc64_130_0.dll").exists():
            return p
    local_app = os.environ.get("LOCALAPPDATA", "")
    cand = Path(local_app) / "Programs" / "Ollama" / "lib" / "ollama" / "cuda_v13"
    if (cand / "nvrtc64_130_0.dll").exists():
        return cand
    raise FileNotFoundError(
        "Could not locate nvrtc64_130_0.dll. Set NVRTC_DIR or install Ollama CUDA v13 runtime."
    )


class CudaSm89Engine:
    """Persistent NVRTC 13.0 + CUDA Driver API handle for erasure_frames_sm89.cu."""

    def __init__(self, cu_path: Path | None = None) -> None:
        self.cu_path = cu_path or _default_cu_path()
        nvrtc_dir = _locate_nvrtc_dir()

        # Prepend directory via SetDllDirectoryA + PATH + preload builtins DLL
        kernel32: Any = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel32.SetDllDirectoryA.argtypes = [ctypes.c_char_p]
        kernel32.SetDllDirectoryA.restype = ctypes.c_int
        kernel32.SetDllDirectoryA(str(nvrtc_dir).encode("ascii"))
        os.environ["PATH"] = str(nvrtc_dir) + os.pathsep + os.environ.get("PATH", "")

        self._h_builtins = ctypes.WinDLL(str(nvrtc_dir / "nvrtc-builtins64_130.dll"))
        self._nvrtc = ctypes.WinDLL(str(nvrtc_dir / "nvrtc64_130_0.dll"))
        self._cuda = ctypes.WinDLL("nvcuda.dll")
        self._bind_signatures()

        self._check_cu(self._cuda.cuInit(0), "cuInit")
        dev = CUdevice()
        self._check_cu(self._cuda.cuDeviceGet(ctypes.byref(dev), 0), "cuDeviceGet")
        name_buf = ctypes.create_string_buffer(256)
        self._check_cu(self._cuda.cuDeviceGetName(name_buf, 256, dev), "cuDeviceGetName")
        self.device_name = name_buf.value.decode("utf-8", errors="replace")

        self._ctx = CUcontext()
        self._check_cu(self._cuda.cuCtxCreate_v2(ctypes.byref(self._ctx), 0, dev), "cuCtxCreate_v2")

        cubin = self._compile_cubin(self.cu_path.read_text(encoding="utf-8"))
        self._mod = CUmodule()
        self._check_cu(self._cuda.cuModuleLoadData(ctypes.byref(self._mod), cubin), "cuModuleLoadData")

        self._fn_eval = CUfunction()
        self._fn_lbfgs = CUfunction()
        self._check_cu(
            self._cuda.cuModuleGetFunction(ctypes.byref(self._fn_eval), self._mod, b"eval_smooth_min_kernel"),
            "cuModuleGetFunction(eval)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(ctypes.byref(self._fn_lbfgs), self._mod, b"lbfgs_smooth_min_kernel"),
            "cuModuleGetFunction(lbfgs)",
        )

    def _bind_signatures(self) -> None:
        n = self._nvrtc
        n.nvrtcCreateProgram.argtypes = [
            ctypes.POINTER(nvrtcProgram),
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_void_p,
        ]
        n.nvrtcCreateProgram.restype = ctypes.c_int
        n.nvrtcCompileProgram.argtypes = [nvrtcProgram, ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
        n.nvrtcCompileProgram.restype = ctypes.c_int
        n.nvrtcGetProgramLogSize.argtypes = [nvrtcProgram, ctypes.POINTER(ctypes.c_size_t)]
        n.nvrtcGetProgramLogSize.restype = ctypes.c_int
        n.nvrtcGetProgramLog.argtypes = [nvrtcProgram, ctypes.c_char_p]
        n.nvrtcGetProgramLog.restype = ctypes.c_int
        n.nvrtcGetCUBINSize.argtypes = [nvrtcProgram, ctypes.POINTER(ctypes.c_size_t)]
        n.nvrtcGetCUBINSize.restype = ctypes.c_int
        n.nvrtcGetCUBIN.argtypes = [nvrtcProgram, ctypes.c_char_p]
        n.nvrtcGetCUBIN.restype = ctypes.c_int
        n.nvrtcDestroyProgram.argtypes = [ctypes.POINTER(nvrtcProgram)]
        n.nvrtcDestroyProgram.restype = ctypes.c_int

        c = self._cuda
        c.cuInit.argtypes = [ctypes.c_uint]
        c.cuInit.restype = ctypes.c_int
        c.cuDeviceGet.argtypes = [ctypes.POINTER(CUdevice), ctypes.c_int]
        c.cuDeviceGet.restype = ctypes.c_int
        c.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, CUdevice]
        c.cuDeviceGetName.restype = ctypes.c_int
        c.cuCtxCreate_v2.argtypes = [ctypes.POINTER(CUcontext), ctypes.c_uint, CUdevice]
        c.cuCtxCreate_v2.restype = ctypes.c_int
        c.cuCtxDestroy_v2.argtypes = [CUcontext]
        c.cuCtxDestroy_v2.restype = ctypes.c_int
        c.cuCtxSynchronize.argtypes = []
        c.cuCtxSynchronize.restype = ctypes.c_int
        c.cuModuleLoadData.argtypes = [ctypes.POINTER(CUmodule), ctypes.c_char_p]
        c.cuModuleLoadData.restype = ctypes.c_int
        c.cuModuleGetFunction.argtypes = [ctypes.POINTER(CUfunction), CUmodule, ctypes.c_char_p]
        c.cuModuleGetFunction.restype = ctypes.c_int
        c.cuMemAlloc_v2.argtypes = [ctypes.POINTER(CUdeviceptr), ctypes.c_size_t]
        c.cuMemAlloc_v2.restype = ctypes.c_int
        c.cuMemFree_v2.argtypes = [CUdeviceptr]
        c.cuMemFree_v2.restype = ctypes.c_int
        c.cuMemcpyHtoD_v2.argtypes = [CUdeviceptr, ctypes.c_void_p, ctypes.c_size_t]
        c.cuMemcpyHtoD_v2.restype = ctypes.c_int
        c.cuMemcpyDtoH_v2.argtypes = [ctypes.c_void_p, CUdeviceptr, ctypes.c_size_t]
        c.cuMemcpyDtoH_v2.restype = ctypes.c_int
        c.cuLaunchKernel.argtypes = [
            CUfunction,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            CUstream,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
        ]
        c.cuLaunchKernel.restype = ctypes.c_int

    def _check_cu(self, rc: int, what: str) -> None:
        if rc != 0:
            raise RuntimeError(f"CUDA driver error {rc} in {what}")

    def _compile_cubin(self, source: str) -> bytes:
        prog = nvrtcProgram()
        rc = self._nvrtc.nvrtcCreateProgram(
            ctypes.byref(prog),
            source.encode("utf-8"),
            b"erasure_frames_sm89.cu",
            0,
            None,
            None,
        )
        if rc != 0:
            raise RuntimeError(f"nvrtcCreateProgram failed rc={rc}")
        opts = (ctypes.c_char_p * 1)(b"--gpu-architecture=sm_89")
        rc = self._nvrtc.nvrtcCompileProgram(prog, 1, opts)
        log_sz = ctypes.c_size_t()
        self._nvrtc.nvrtcGetProgramLogSize(prog, ctypes.byref(log_sz))
        log_str = ""
        if log_sz.value > 1:
            buf = ctypes.create_string_buffer(log_sz.value)
            self._nvrtc.nvrtcGetProgramLog(prog, buf)
            log_str = buf.value.decode("utf-8", errors="replace")
        if rc != 0:
            self._nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))
            raise RuntimeError(f"NVRTC compile failed rc={rc}:\n{log_str}")
        cubin_sz = ctypes.c_size_t()
        self._nvrtc.nvrtcGetCUBINSize(prog, ctypes.byref(cubin_sz))
        cubin_buf = ctypes.create_string_buffer(cubin_sz.value)
        self._nvrtc.nvrtcGetCUBIN(prog, cubin_buf)
        self._nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))
        return cubin_buf.raw

    def _alloc_htod(self, arr: np.ndarray) -> CUdeviceptr:
        arr_c = np.ascontiguousarray(arr)
        ptr = CUdeviceptr()
        nbytes = max(arr_c.nbytes, 8)
        self._check_cu(self._cuda.cuMemAlloc_v2(ctypes.byref(ptr), nbytes), "cuMemAlloc_v2")
        if arr_c.nbytes > 0:
            self._check_cu(self._cuda.cuMemcpyHtoD_v2(ptr, arr_c.ctypes.data, arr_c.nbytes), "cuMemcpyHtoD_v2")
        return ptr

    def _alloc_empty(self, nbytes: int) -> CUdeviceptr:
        ptr = CUdeviceptr()
        self._check_cu(self._cuda.cuMemAlloc_v2(ctypes.byref(ptr), max(nbytes, 8)), "cuMemAlloc_v2")
        return ptr

    def _dtoh(self, ptr: CUdeviceptr, out: np.ndarray) -> None:
        self._check_cu(self._cuda.cuMemcpyDtoH_v2(out.ctypes.data, ptr, out.nbytes), "cuMemcpyDtoH_v2")

    def _free(self, *ptrs: CUdeviceptr) -> None:
        for p in ptrs:
            if p.value:
                self._cuda.cuMemFree_v2(p)

    def close(self) -> None:
        if getattr(self, "_ctx", None) and self._ctx.value:
            self._cuda.cuCtxDestroy_v2(self._ctx)
            self._ctx = CUcontext()

    def __enter__(self) -> CudaSm89Engine:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def eval_batch(
        self,
        V_batch: np.ndarray,
        beta: float,
        tight_pen: float = 0.0,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Evaluate objective, min_vol, and Riemannian tangent gradient on batch (B, d, n)."""
        B, d, n = V_batch.shape
        if d not in (3, 4, 5) or n > 16:
            raise ValueError(f"Unsupported shape ({d}, {n}); requires d in {{3,4,5}}, n <= 16.")
        combos = all_subsets(n, d).astype(np.uint8)
        M = combos.shape[0]
        if M > 2560:
            raise ValueError(f"Too many subsets M={M} > 2560")

        # Pack column-major per frame: (B, n, d) contiguous -> flat [j*d + r]
        V_cm = np.ascontiguousarray(V_batch.transpose(0, 2, 1), dtype=np.float64)
        d_V = self._alloc_htod(V_cm)
        d_combos = self._alloc_htod(combos)
        d_obj = self._alloc_empty(B * 8)
        d_mv = self._alloc_empty(B * 8)
        d_grad = self._alloc_empty(V_cm.nbytes)

        try:
            a_d = ctypes.c_int(d)
            a_n = ctypes.c_int(n)
            a_M = ctypes.c_int(M)
            a_beta = ctypes.c_double(beta)
            a_tp = ctypes.c_double(tight_pen)
            params = (ctypes.c_void_p * 10)(
                ctypes.addressof(d_V),
                ctypes.addressof(d_obj),
                ctypes.addressof(d_mv),
                ctypes.addressof(d_grad),
                ctypes.addressof(d_combos),
                ctypes.addressof(a_d),
                ctypes.addressof(a_n),
                ctypes.addressof(a_M),
                ctypes.addressof(a_beta),
                ctypes.addressof(a_tp),
            )
            self._check_cu(
                self._cuda.cuLaunchKernel(self._fn_eval, B, 1, 1, 128, 1, 1, 0, None, params, None),
                "cuLaunchKernel(eval)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize(eval)")

            obj = np.empty(B, dtype=np.float64)
            mv = np.empty(B, dtype=np.float64)
            grad_cm = np.empty_like(V_cm)
            self._dtoh(d_obj, obj)
            self._dtoh(d_mv, mv)
            self._dtoh(d_grad, grad_cm)
            return obj, mv, grad_cm.transpose(0, 2, 1).copy()
        finally:
            self._free(d_V, d_combos, d_obj, d_mv, d_grad)

    def run_multistart(
        self,
        V_inits: np.ndarray,
        betas: tuple[float, ...] = (20.0, 100.0, 500.0, 2500.0, 12000.0, 50000.0),
        iters_per_stage: tuple[int, ...] | int = 200,
        tight_pen: float = 0.0,
        mode: str = "abs",
        eps_log: float = 1e-8,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Run batched Riemannian L-BFGS smooth-min optimization across B restarts on sm_89.

        Args:
            V_inits: (B, d, n) array of initial frames.
            betas: continuation schedule.
            iters_per_stage: max L-BFGS iterations per stage.
            tight_pen: 0.0 for unconstrained, > 0 for FUNTF penalty.
            mode: 'abs' (smooth |det| = sqrt(det^2+eps), non-vanishing grad + chirotope tunneling),
                  'linear' (det^2), or 'log' (log(det^2+eps), chirotope-preserving).
            eps_log: smoothing floor epsilon inside sqrt(w_S + eps_log) or log(w_S + eps_log).
        Returns:
            (V_out (B, d, n), min_vols (B,)) in original restart order.
        """
        B, d, n = V_inits.shape
        if d not in (3, 4, 5) or n > 16:
            raise ValueError(f"Unsupported shape ({d}, {n}); requires d in {{3,4,5}}, n <= 16.")
        mode_map = {"linear": 0, "log": 1, "abs": 2}
        if mode not in mode_map:
            raise ValueError(f"mode must be one of {list(mode_map)}, got {mode!r}")
        mode_int = mode_map[mode]
        combos = all_subsets(n, d).astype(np.uint8)
        M = combos.shape[0]
        if M > 2560:
            raise ValueError(f"Too many subsets M={M} > 2560")

        betas_arr = np.asarray(betas, dtype=np.float64)
        if isinstance(iters_per_stage, int):
            iters_arr = np.full(betas_arr.size, iters_per_stage, dtype=np.int32)
        else:
            iters_arr = np.asarray(iters_per_stage, dtype=np.int32)
        assert betas_arr.size == iters_arr.size

        V_norm = np.stack([normalize_cols(V_inits[b]) for b in range(B)], axis=0)
        V_cm = np.ascontiguousarray(V_norm.transpose(0, 2, 1), dtype=np.float64)

        d_V_in = self._alloc_htod(V_cm)
        d_V_out = self._alloc_empty(V_cm.nbytes)
        d_mv = self._alloc_empty(B * 8)
        d_combos = self._alloc_htod(combos)
        d_betas = self._alloc_htod(betas_arr)
        d_iters = self._alloc_htod(iters_arr)

        try:
            a_ns = ctypes.c_int(int(betas_arr.size))
            a_d = ctypes.c_int(d)
            a_n = ctypes.c_int(n)
            a_M = ctypes.c_int(M)
            a_tp = ctypes.c_double(tight_pen)
            a_mode = ctypes.c_int(mode_int)
            a_eps = ctypes.c_double(eps_log)
            params = (ctypes.c_void_p * 13)(
                ctypes.addressof(d_V_in),
                ctypes.addressof(d_V_out),
                ctypes.addressof(d_mv),
                ctypes.addressof(d_combos),
                ctypes.addressof(d_betas),
                ctypes.addressof(d_iters),
                ctypes.addressof(a_ns),
                ctypes.addressof(a_d),
                ctypes.addressof(a_n),
                ctypes.addressof(a_M),
                ctypes.addressof(a_tp),
                ctypes.addressof(a_mode),
                ctypes.addressof(a_eps),
            )
            self._check_cu(
                self._cuda.cuLaunchKernel(self._fn_lbfgs, B, 1, 1, 128, 1, 1, 0, None, params, None),
                "cuLaunchKernel(lbfgs)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize(lbfgs)")

            V_out_cm = np.empty_like(V_cm)
            mv_out = np.empty(B, dtype=np.float64)
            self._dtoh(d_V_out, V_out_cm)
            self._dtoh(d_mv, mv_out)
            return V_out_cm.transpose(0, 2, 1).copy(), mv_out
        finally:
            self._free(d_V_in, d_V_out, d_mv, d_combos, d_betas, d_iters)
