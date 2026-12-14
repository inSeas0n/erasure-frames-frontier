"""Clean-room character-consistent equivariant frame generator for V_min(d, n).

Enumerates exact projective and linear representations of cyclic/dihedral groups
C_p, D_p, C~_p across divisors p | n, p | (n-1), p | (n-2), preserving exact
character compatibility (Palais' Principle of Symmetric Criticality) so sm_89
multi-temperature Riemannian L-BFGS converges cleanly inside every equivariant stratum.
"""

from __future__ import annotations

import math

import numpy as np

from erasure_frames.core import normalize_cols


def _valid_freqs_exact(p: int, anti_periodic: bool) -> list[int]:
    if anti_periodic:
        return [h for h in range(1, p) if h % 2 == 1]
    return list(range(1, (p + 1) // 2))


def _valid_z_modes(p: int, anti_periodic: bool) -> list[str]:
    if not anti_periodic:
        return ["const", "alt"] if (p % 2 == 0) else ["const"]
    return ["alt"] if (p % 2 == 1) else ["zero"]


def generate_p_family_seeds(
    d: int,
    n: int,
    p: int,
    n_poles: int,
    anti: bool,
    B: int,
    rng: np.random.Generator,
    jitter_frac: float = 0.0,
) -> np.ndarray:
    """Generate B character-consistent seeds for (n_poles fixed + m_orb orbits of size p)."""
    rem = n - n_poles
    assert rem > 0 and rem % p == 0
    m_orb = rem // p
    base_t = ((math.pi / p) if anti else (2.0 * math.pi / p)) * np.arange(p, dtype=np.float64)
    freqs = _valid_freqs_exact(p, anti)
    if not freqs:
        return np.stack([normalize_cols(rng.normal(size=(d, n))) for _ in range(B)], axis=0)
    z_modes = _valid_z_modes(p, anti)

    seeds: list[np.ndarray] = []
    for idx in range(B):
        V = np.zeros((d, n), dtype=np.float64)
        col = 0
        # Place poles inside the fixed/1D invariant subspace(s)
        if n_poles == 1:
            V[0, 0] = 1.0
            col = 1
        elif n_poles == 2:
            if d == 3:
                # 2 vectors in R^1 (+) R^2_0 (e.g., (z, +-r, 0))
                ang_p = float(rng.uniform(0.15, math.pi / 2.0 - 0.15))
                V[:, 0] = [math.cos(ang_p), math.sin(ang_p), 0.0]
                V[:, 1] = [math.cos(ang_p), -math.sin(ang_p), 0.0]
            elif d == 4:
                ang_p = float(rng.uniform(0.15, math.pi / 2.0 - 0.15))
                V[:, 0] = [math.cos(ang_p), 0.0, math.sin(ang_p), 0.0]
                V[:, 1] = [math.cos(ang_p), 0.0, -math.sin(ang_p), 0.0]
            else:
                # d == 5: 2-orbit in R^1 (+) R^1_b (matches [4, 4, 2] structure!)
                ang_p = float(rng.uniform(0.15, math.pi / 2.0 - 0.15))
                V[:, 0] = [math.cos(ang_p), math.sin(ang_p), 0.0, 0.0, 0.0]
                V[:, 1] = [math.cos(ang_p), -math.sin(ang_p), 0.0, 0.0, 0.0]
            col = 2

        if d == 3:
            h = freqs[idx % len(freqs)]
            z_mode = z_modes[idx % len(z_modes)]
            sgn = ((-1.0) ** np.arange(p)) if z_mode == "alt" else np.ones(p)
            for orb in range(m_orb):
                z = 0.0 if (z_mode == "zero" or (orb == 0 and idx % 7 == 0)) else float(rng.uniform(-0.95, 0.95))
                r = math.sqrt(max(1.0 - z * z, 1e-6))
                phi = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
                ang = h * base_t + phi
                V[0, col : col + p] = z * sgn
                V[1, col : col + p] = r * np.cos(ang)
                V[2, col : col + p] = r * np.sin(ang)
                col += p
        elif d == 4:
            pairs = [(h1, h2) for h1 in freqs for h2 in freqs if h1 <= h2]
            h1, h2 = pairs[idx % len(pairs)]
            for orb in range(m_orb):
                alpha = float(rng.uniform(0.10, math.pi / 2.0 - 0.10))
                r1, r2 = math.cos(alpha), math.sin(alpha)
                phi1 = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
                phi2 = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
                ch2 = -1.0 if (idx % 4 == 1 and orb % 2 == 1) else 1.0
                a1 = h1 * base_t + phi1
                a2 = ch2 * h2 * base_t + phi2
                V[0, col : col + p] = r1 * np.cos(a1)
                V[1, col : col + p] = r1 * np.sin(a1)
                V[2, col : col + p] = r2 * np.cos(a2)
                V[3, col : col + p] = r2 * np.sin(a2)
                col += p
        elif d == 5:
            pairs = [(h1, h2) for h1 in freqs for h2 in freqs if h1 <= h2]
            h1, h2 = pairs[idx % len(pairs)]
            z_mode = z_modes[idx % len(z_modes)]
            sgn = ((-1.0) ** np.arange(p)) if z_mode == "alt" else np.ones(p)
            for orb in range(m_orb):
                w = rng.normal(size=3)
                w /= max(float(np.linalg.norm(w)), 1e-12)
                z = 0.0 if z_mode == "zero" else float(w[0])
                rem_r = math.sqrt(max(1.0 - z * z, 1e-6))
                th_r = float(rng.uniform(0.10, math.pi / 2.0 - 0.10))
                r1, r2 = rem_r * math.cos(th_r), rem_r * math.sin(th_r)
                phi1 = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
                phi2 = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
                ch2 = -1.0 if (idx % 4 == 1 and orb % 2 == 1) else 1.0
                a1 = h1 * base_t + phi1
                a2 = ch2 * h2 * base_t + phi2
                V[0, col : col + p] = z * sgn
                V[1, col : col + p] = r1 * np.cos(a1)
                V[2, col : col + p] = r1 * np.sin(a1)
                V[3, col : col + p] = r2 * np.cos(a2)
                V[4, col : col + p] = r2 * np.sin(a2)
                col += p

        if jitter_frac > 0.0 and rng.random() < jitter_frac:
            V = V + float(rng.uniform(2e-3, 3e-2)) * rng.normal(size=(d, n))
        seeds.append(normalize_cols(V))
    return np.stack(seeds, axis=0)


def generate_equivariant_seeds(
    d: int,
    n: int,
    total_seeds: int,
    rng: np.random.Generator,
    frac_equiv: float = 0.80,
) -> np.ndarray:
    """Return (total_seeds, d, n) clean-room equivariant + Platonic + random seeds."""
    configs: list[tuple[int, int, bool, int]] = []
    for n_poles in (0, 1, 2):
        rem = n - n_poles
        if rem < 3:
            continue
        for p in range(3, rem + 1):
            if rem % p == 0:
                m_orb = rem // p
                w = 4 if (n_poles == 0 and m_orb <= 4) else (2 if n_poles == 2 and m_orb <= 3 else 1)
                configs.append((p, n_poles, False, w))
                configs.append((p, n_poles, True, w))

    n_equiv = int(total_seeds * frac_equiv)
    tot_w = max(sum(w for _, _, _, w in configs), 1)
    batches: list[np.ndarray] = []
    for p, n_poles, anti, w in configs:
        q = max(8, int(round(n_equiv * w / tot_w)))
        batches.append(generate_p_family_seeds(d, n, p, n_poles, anti, q, rng, jitter_frac=0.15))

    # Special Platonic / Klein V_4 seeds
    extra: list[np.ndarray] = []
    if d == 3 and n == 10:
        phi = (1.0 + math.sqrt(5.0)) / 2.0
        rho = phi - 1.0
        extra.append(
            normalize_cols(
                np.array(
                    [
                        [1, 1, 1, 1, 0, 0, rho, -rho, phi, phi],
                        [1, 1, -1, -1, rho, -rho, phi, phi, 0, 0],
                        [1, -1, 1, -1, phi, phi, 0, 0, rho, -rho],
                    ],
                    dtype=np.float64,
                )
            )
        )
    if d == 3 and n == 6:
        phi = (1.0 + math.sqrt(5.0)) / 2.0
        extra.append(
            normalize_cols(
                np.array(
                    [
                        [0.0, 0.0, 1.0, 1.0, phi, -phi],
                        [1.0, -1.0, phi, -phi, 0.0, 0.0],
                        [phi, phi, 0.0, 0.0, 1.0, 1.0],
                    ],
                    dtype=np.float64,
                )
            )
        )
    if d == 3 and n % 2 == 0:
        for _ in range(min(64, total_seeds // 12)):
            cols: list[list[float]] = []
            rem = n
            while rem >= 4 and rng.random() < 0.7:
                x, y, z = rng.uniform(0.1, 1.0, size=3)
                for sy in (1.0, -1.0):
                    for sz in (1.0, -1.0):
                        cols.append([float(x), sy * float(y), sz * float(z)])
                rem -= 4
            while rem >= 2:
                a, b = rng.uniform(0.1, 1.0, size=2)
                if rng.random() < 0.5:
                    cols.extend([[float(a), float(b), 0.0], [float(a), -float(b), 0.0]])
                else:
                    cols.extend([[float(a), 0.0, float(b)], [float(a), 0.0, -float(b)]])
                rem -= 2
            extra.append(normalize_cols(np.array(cols[:n], dtype=np.float64).T))

    if extra:
        batches.append(np.stack(extra, axis=0))

    arr = np.concatenate(batches, axis=0) if batches else np.empty((0, d, n), dtype=np.float64)
    n_rand = max(total_seeds - arr.shape[0], total_seeds // 6)
    if arr.shape[0] > total_seeds - n_rand:
        keep = rng.choice(arr.shape[0], size=total_seeds - n_rand, replace=False)
        arr = arr[keep]
    rand_arr = np.stack([normalize_cols(rng.normal(size=(d, n))) for _ in range(total_seeds - arr.shape[0])], axis=0)
    return np.concatenate([arr, rand_arr], axis=0)
