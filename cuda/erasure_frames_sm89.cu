// erasure_frames_sm89.cu — Zero-header FP64 sm_89 CUDA smooth-min Riemannian L-BFGS engine
// for Erasure-Robust Measurement Frames V_min(d, n) (d in {3, 4, 5}, n <= 16, M = C(n, d) <= 2560).
//
// Compiled directly via NVRTC 13.0 (--gpu-architecture=sm_89, no headers, no fast-math).
// Layout: each frame V has n columns of length d stored column-major: V[j * d + r] = v_{r, j}.
// One CUDA block (128 threads) owns one independent restart in 100% on-chip shared memory.

#define BLOCK_SIZE 128
#define MAX_P 80
#define MAX_SUBSETS 2560
#define M_HIST 8

__device__ __forceinline__ double det3_val(const double a[9]) {
    // Column-major 3x3: col k is a[3*k + r]
    double c0 = a[4] * a[8] - a[5] * a[7];
    double c1 = a[5] * a[6] - a[3] * a[8];
    double c2 = a[3] * a[7] - a[4] * a[6];
    return a[0] * c0 + a[1] * c1 + a[2] * c2;
}

__device__ __forceinline__ double det3_and_cof(const double a[9], double cof[9]) {
    // Column-major 3x3: cof[3*k + r] = d(det(A))/d(A[r, k])
    cof[0] = a[4] * a[8] - a[5] * a[7];
    cof[1] = a[5] * a[6] - a[3] * a[8];
    cof[2] = a[3] * a[7] - a[4] * a[6];

    cof[3] = a[2] * a[7] - a[1] * a[8];
    cof[4] = a[0] * a[8] - a[2] * a[6];
    cof[5] = a[1] * a[6] - a[0] * a[7];

    cof[6] = a[1] * a[5] - a[2] * a[4];
    cof[7] = a[2] * a[3] - a[0] * a[5];
    cof[8] = a[0] * a[4] - a[1] * a[3];

    return a[0] * cof[0] + a[1] * cof[1] + a[2] * cof[2];
}

__device__ __forceinline__ double det4_val(const double a[16]) {
    // Column-major 4x4: A[r, c] = a[4*c + r]
    // 2x2 minors of cols (0,1)
    double s0 = a[0] * a[5] - a[1] * a[4];   // rows (0,1)
    double s1 = a[0] * a[6] - a[2] * a[4];   // rows (0,2)
    double s2 = a[0] * a[7] - a[3] * a[4];   // rows (0,3)
    double s3 = a[1] * a[6] - a[2] * a[5];   // rows (1,2)
    double s4 = a[1] * a[7] - a[3] * a[5];   // rows (1,3)
    double s5 = a[2] * a[7] - a[3] * a[6];   // rows (2,3)
    // 2x2 minors of cols (2,3)
    double c5 = a[10] * a[15] - a[11] * a[14]; // rows (2,3)
    double c4 = a[9]  * a[15] - a[11] * a[13]; // rows (1,3)
    double c3 = a[9]  * a[14] - a[10] * a[13]; // rows (1,2)
    double c2 = a[8]  * a[15] - a[11] * a[12]; // rows (0,3)
    double c1 = a[8]  * a[14] - a[10] * a[12]; // rows (0,2)
    double c0 = a[8]  * a[13] - a[9]  * a[12]; // rows (0,1)
    return s0 * c5 - s1 * c4 + s2 * c3 + s3 * c2 - s4 * c1 + s5 * c0;
}

__device__ __forceinline__ double det4_and_cof(const double a[16], double cof[16]) {
    // Exact singularity-safe 4x4 determinant + cofactor matrix using 2x2 minors of cols (0,1) and (2,3).
    // Column-major: A[r, c] = a[4*c + r], cof[4*c + r] = d(det A)/d(A[r, c]).
    double s0 = a[0] * a[5] - a[1] * a[4];
    double s1 = a[0] * a[6] - a[2] * a[4];
    double s2 = a[0] * a[7] - a[3] * a[4];
    double s3 = a[1] * a[6] - a[2] * a[5];
    double s4 = a[1] * a[7] - a[3] * a[5];
    double s5 = a[2] * a[7] - a[3] * a[6];

    double c5 = a[10] * a[15] - a[11] * a[14];
    double c4 = a[9]  * a[15] - a[11] * a[13];
    double c3 = a[9]  * a[14] - a[10] * a[13];
    double c2 = a[8]  * a[15] - a[11] * a[12];
    double c1 = a[8]  * a[14] - a[10] * a[12];
    double c0 = a[8]  * a[13] - a[9]  * a[12];

    // Col 0 cofactors (expand along col 1 * cols(2,3))
    cof[0] =  a[5] * c5 - a[6] * c4 + a[7] * c3;
    cof[1] = -a[4] * c5 + a[6] * c2 - a[7] * c1;
    cof[2] =  a[4] * c4 - a[5] * c2 + a[7] * c0;
    cof[3] = -a[4] * c3 + a[5] * c1 - a[6] * c0;

    // Col 1 cofactors (expand along col 0 * cols(2,3))
    cof[4] = -a[1] * c5 + a[2] * c4 - a[3] * c3;
    cof[5] =  a[0] * c5 - a[2] * c2 + a[3] * c1;
    cof[6] = -a[0] * c4 + a[1] * c2 - a[3] * c0;
    cof[7] =  a[0] * c3 - a[1] * c1 + a[2] * c0;

    // Col 2 cofactors (expand along col 3 * cols(0,1))
    cof[8]  =  a[13] * s5 - a[14] * s4 + a[15] * s3;
    cof[9]  = -a[12] * s5 + a[14] * s2 - a[15] * s1;
    cof[10] =  a[12] * s4 - a[13] * s2 + a[15] * s0;
    cof[11] = -a[12] * s3 + a[13] * s1 - a[14] * s0;

    // Col 3 cofactors (expand along col 2 * cols(0,1))
    cof[12] = -a[9] * s5 + a[10] * s4 - a[11] * s3;
    cof[13] =  a[8] * s5 - a[10] * s2 + a[11] * s1;
    cof[14] = -a[8] * s4 + a[9]  * s2 - a[11] * s0;
    cof[15] =  a[8] * s3 - a[9]  * s1 + a[10] * s0;

    return s0 * c5 - s1 * c4 + s2 * c3 + s3 * c2 - s4 * c1 + s5 * c0;
}

__device__ __forceinline__ double det5_val(const double a[25]) {
    // Fast partial-pivoted Gaussian elimination on 5x5 matrix (column-major: A[r, c] = a[5*c + r]).
    double m[5][5];
    for (int c = 0; c < 5; ++c) {
        for (int r = 0; r < 5; ++r) {
            m[r][c] = a[5 * c + r];
        }
    }
    double det = 1.0;
    for (int k = 0; k < 5; ++k) {
        int piv = k;
        double maxv = fabs(m[k][k]);
        for (int r = k + 1; r < 5; ++r) {
            double v = fabs(m[r][k]);
            if (v > maxv) {
                maxv = v;
                piv = r;
            }
        }
        if (maxv < 1e-15) return 0.0;
        if (piv != k) {
            for (int c = k; c < 5; ++c) {
                double tmp = m[k][c];
                m[k][c] = m[piv][c];
                m[piv][c] = tmp;
            }
            det = -det;
        }
        double diag = m[k][k];
        det *= diag;
        double inv_d = 1.0 / diag;
        for (int r = k + 1; r < 5; ++r) {
            double factor = m[r][k] * inv_d;
            for (int c = k + 1; c < 5; ++c) {
                m[r][c] -= factor * m[k][c];
            }
        }
    }
    return det;
}

__device__ __forceinline__ double det5_and_dvol(const double a[25], double dvol[25]) {
    // Computes det(A) and d(det(A)^2)/d(A) = 2 * det(A) * cof(A) (column-major).
    // Uses partial-pivoted LU + triangular solves when |det| > 1e-10, and exact 4x4 minor fallback
    // when near-singular (zero NaN/Inf guarantee).
    double lu[5][5];
    int perm[5] = {0, 1, 2, 3, 4};
    for (int c = 0; c < 5; ++c) {
        for (int r = 0; r < 5; ++r) {
            lu[r][c] = a[5 * c + r];
        }
    }
    double det = 1.0;
    bool singular = false;
    for (int k = 0; k < 5; ++k) {
        int piv = k;
        double maxv = fabs(lu[k][k]);
        for (int r = k + 1; r < 5; ++r) {
            double v = fabs(lu[r][k]);
            if (v > maxv) {
                maxv = v;
                piv = r;
            }
        }
        if (maxv < 1e-11) {
            singular = true;
            break;
        }
        if (piv != k) {
            for (int c = 0; c < 5; ++c) {
                double tmp = lu[k][c];
                lu[k][c] = lu[piv][c];
                lu[piv][c] = tmp;
            }
            int tp = perm[k];
            perm[k] = perm[piv];
            perm[piv] = tp;
            det = -det;
        }
        double diag = lu[k][k];
        det *= diag;
        double inv_d = 1.0 / diag;
        for (int r = k + 1; r < 5; ++r) {
            double factor = lu[r][k] * inv_d;
            lu[r][k] = factor;
            for (int c = k + 1; c < 5; ++c) {
                lu[r][c] -= factor * lu[k][c];
            }
        }
    }

    if (!singular && fabs(det) > 1e-10) {
        // Solve A^{-T}: we have P A = L U => A^{-1} = U^{-1} L^{-1} P => A^{-T} = P^T L^{-T} U^{-T}.
        // Compute columns of A^{-T}: col c of A^{-T} is row c of A^{-1}.
        // Solve U^T y = e_c, then L^T z = y, then scatter z[k] to row perm[k] of col c!
        double scale = 2.0 * det * det;
        for (int c = 0; c < 5; ++c) {
            double y[5];
            for (int i = 0; i < 5; ++i) {
                double rhs = (i == c) ? 1.0 : 0.0;
                for (int j = 0; j < i; ++j) {
                    rhs -= lu[j][i] * y[j];
                }
                y[i] = rhs / lu[i][i];
            }
            double z[5];
            for (int i = 4; i >= 0; --i) {
                double rhs = y[i];
                for (int j = i + 1; j < 5; ++j) {
                    rhs -= lu[j][i] * z[j];
                }
                z[i] = rhs;
            }
            for (int k = 0; k < 5; ++k) {
                dvol[5 * c + perm[k]] = scale * z[k];
            }
        }
        return det;
    }

    // Singularity-safe exact 5x5 cofactor fallback via 4x4 minors
    double cof[25];
    for (int col = 0; col < 5; ++col) {
        for (int row = 0; row < 5; ++row) {
            double sub[16];
            int sc = 0;
            for (int c = 0; c < 5; ++c) {
                if (c == col) continue;
                int sr = 0;
                for (int r = 0; r < 5; ++r) {
                    if (r == row) continue;
                    sub[4 * sc + sr] = a[5 * c + r];
                    sr++;
                }
                sc++;
            }
            double m4 = det4_val(sub);
            cof[5 * col + row] = (((row + col) & 1) ? -m4 : m4);
        }
    }
    double exact_det = a[0] * cof[0] + a[1] * cof[1] + a[2] * cof[2] + a[3] * cof[3] + a[4] * cof[4];
    double s2 = 2.0 * exact_det;
    for (int i = 0; i < 25; ++i) dvol[i] = s2 * cof[i];
    return exact_det;
}

__device__ __forceinline__ double block_reduce_min(double val, double* s_red, int tid) {
    s_red[tid] = val;
    __syncthreads();
    for (int s = BLOCK_SIZE >> 1; s > 0; s >>= 1) {
        if (tid < s) {
            double other = s_red[tid + s];
            if (!(other == other) || other < s_red[tid]) s_red[tid] = other;
        }
        __syncthreads();
    }
    double out = s_red[0];
    __syncthreads();
    return out;
}

__device__ __forceinline__ double block_reduce_sum(double val, double* s_red, int tid) {
    s_red[tid] = val;
    __syncthreads();
    for (int s = BLOCK_SIZE >> 1; s > 0; s >>= 1) {
        if (tid < s) {
            s_red[tid] += s_red[tid + s];
        }
        __syncthreads();
    }
    double out = s_red[0];
    __syncthreads();
    return out;
}

// Mode 0: linear smooth-min on w_m = det^2
// Mode 1: log-power smooth-min on log(w_m + eps) (chirotope-preserving polish)
// Mode 2: smooth-abs smooth-min on u_m = sqrt(w_m + eps) ~= |det| (NON-VANISHING gradient + free chirotope tunneling!)
__device__ void eval_obj_and_grad(
    int d,
    int n,
    int M,
    const unsigned char* __restrict__ combos,
    double beta,
    double tight_pen,
    int mode,
    double eps_log,
    const double* s_V,
    double* s_w,
    double* s_G,
    double* s_red,
    double* s_R,
    bool need_grad,
    double* out_obj,
    double* out_min_vol
) {
    int tid = threadIdx.x;
    int P = d * n;

    // Pass 1: evaluate w_m = det(V_S)^2 for all subsets
    double local_min = 1e300;
    for (int m = tid; m < M; m += BLOCK_SIZE) {
        double det = 0.0;
        const unsigned char* sc = combos + m * d;
        if (d == 3) {
            double a[9];
            for (int k = 0; k < 3; ++k) {
                int base = ((int)sc[k]) * 3;
                a[3 * k + 0] = s_V[base + 0];
                a[3 * k + 1] = s_V[base + 1];
                a[3 * k + 2] = s_V[base + 2];
            }
            det = det3_val(a);
        } else if (d == 4) {
            double a[16];
            for (int k = 0; k < 4; ++k) {
                int base = ((int)sc[k]) * 4;
                a[4 * k + 0] = s_V[base + 0];
                a[4 * k + 1] = s_V[base + 1];
                a[4 * k + 2] = s_V[base + 2];
                a[4 * k + 3] = s_V[base + 3];
            }
            det = det4_val(a);
        } else {
            double a[25];
            for (int k = 0; k < 5; ++k) {
                int base = ((int)sc[k]) * 5;
                a[5 * k + 0] = s_V[base + 0];
                a[5 * k + 1] = s_V[base + 1];
                a[5 * k + 2] = s_V[base + 2];
                a[5 * k + 3] = s_V[base + 3];
                a[5 * k + 4] = s_V[base + 4];
            }
            det = det5_val(a);
        }
        double w = det * det;
        if (!(w == w) || w > 1e100) w = -1.0;
        s_w[m] = w;
        if (w < local_min) local_min = w;
    }

    double m_min = block_reduce_min(local_min, s_red, tid);
    if (!(m_min == m_min) || m_min < 0.0) {
        *out_obj = 1e300;
        *out_min_vol = -1.0;
        if (need_grad) {
            if (tid < P) s_G[tid] = 0.0;
            __syncthreads();
        }
        return;
    }

    // Special power-sum tunneling stage: if beta < 0.0, maximize (1/M) sum_m (w_m + eps_log)^q where q = -beta in (0, 1).
    // Strictly equalizes subset volumes (concave in w_m) while staying finite at det=0 for barrier-free chirotope tunneling!
    if (beta < 0.0) {
        double q = -beta;
        double inv_M = 1.0 / ((double)M);
        double loc_sum = 0.0;
        for (int m = tid; m < M; m += BLOCK_SIZE) {
            loc_sum += pow(s_w[m] + eps_log, q);
        }
        double f_pow = inv_M * block_reduce_sum(loc_sum, s_red, tid);
        double pen_t = 0.0;
        if (tight_pen > 0.0) {
            if (tid < d * d) {
                int r = tid / d;
                int c = tid % d;
                double acc = 0.0;
                for (int j = 0; j < n; ++j) acc += s_V[j * d + r] * s_V[j * d + c];
                if (r == c) acc -= ((double)n) / ((double)d);
                s_R[tid] = acc;
            }
            __syncthreads();
            double rr = (tid < d * d) ? (s_R[tid] * s_R[tid]) : 0.0;
            pen_t = 0.5 * tight_pen * block_reduce_sum(rr, s_red, tid);
        }
        *out_obj = -f_pow + pen_t;
        *out_min_vol = m_min;
        if (!need_grad) return;

        if (tid < P) s_G[tid] = 0.0;
        __syncthreads();
        double coeff = -q * inv_M;
        for (int m = tid; m < M; m += BLOCK_SIZE) {
            double wt = coeff * pow(s_w[m] + eps_log, q - 1.0);
            const unsigned char* sc = combos + m * d;
            if (d == 3) {
                double a[9], cof[9];
                for (int k = 0; k < 3; ++k) {
                    int base = ((int)sc[k]) * 3;
                    a[3 * k + 0] = s_V[base + 0];
                    a[3 * k + 1] = s_V[base + 1];
                    a[3 * k + 2] = s_V[base + 2];
                }
                double det = det3_and_cof(a, cof);
                double fac = wt * 2.0 * det;
                for (int k = 0; k < 3; ++k) {
                    int base = ((int)sc[k]) * 3;
                    atomicAdd(&s_G[base + 0], fac * cof[3 * k + 0]);
                    atomicAdd(&s_G[base + 1], fac * cof[3 * k + 1]);
                    atomicAdd(&s_G[base + 2], fac * cof[3 * k + 2]);
                }
            } else if (d == 4) {
                double a[16], cof[16];
                for (int k = 0; k < 4; ++k) {
                    int base = ((int)sc[k]) * 4;
                    a[4 * k + 0] = s_V[base + 0];
                    a[4 * k + 1] = s_V[base + 1];
                    a[4 * k + 2] = s_V[base + 2];
                    a[4 * k + 3] = s_V[base + 3];
                }
                double det = det4_and_cof(a, cof);
                double fac = wt * 2.0 * det;
                for (int k = 0; k < 4; ++k) {
                    int base = ((int)sc[k]) * 4;
                    atomicAdd(&s_G[base + 0], fac * cof[4 * k + 0]);
                    atomicAdd(&s_G[base + 1], fac * cof[4 * k + 1]);
                    atomicAdd(&s_G[base + 2], fac * cof[4 * k + 2]);
                    atomicAdd(&s_G[base + 3], fac * cof[4 * k + 3]);
                }
            } else {
                double a[25], dvol[25];
                for (int k = 0; k < 5; ++k) {
                    int base = ((int)sc[k]) * 5;
                    a[5 * k + 0] = s_V[base + 0];
                    a[5 * k + 1] = s_V[base + 1];
                    a[5 * k + 2] = s_V[base + 2];
                    a[5 * k + 3] = s_V[base + 3];
                    a[5 * k + 4] = s_V[base + 4];
                }
                det5_and_dvol(a, dvol);
                for (int k = 0; k < 5; ++k) {
                    int base = ((int)sc[k]) * 5;
                    atomicAdd(&s_G[base + 0], wt * dvol[5 * k + 0]);
                    atomicAdd(&s_G[base + 1], wt * dvol[5 * k + 1]);
                    atomicAdd(&s_G[base + 2], wt * dvol[5 * k + 2]);
                    atomicAdd(&s_G[base + 3], wt * dvol[5 * k + 3]);
                    atomicAdd(&s_G[base + 4], wt * dvol[5 * k + 4]);
                }
            }
        }
        __syncthreads();
        if (tight_pen > 0.0 && tid < P) {
            int j = tid / d;
            int r = tid % d;
            double acc = 0.0;
            for (int c = 0; c < d; ++c) acc += s_R[r * d + c] * s_V[j * d + c];
            s_G[tid] += 2.0 * tight_pen * acc;
        }
        __syncthreads();
        if (tid < n) {
            int base = tid * d;
            double dot = 0.0;
            for (int r = 0; r < d; ++r) dot += s_G[base + r] * s_V[base + r];
            for (int r = 0; r < d; ++r) s_G[base + r] -= dot * s_V[base + r];
        }
        __syncthreads();
        return;
    }

    double log_m_eps = (mode == 1) ? log(m_min + eps_log) : 0.0;
    double sqrt_m_eps = (mode == 2) ? sqrt(m_min + eps_log) : 0.0;
    double local_sum_exp = 0.0;
    for (int m = tid; m < M; m += BLOCK_SIZE) {
        double arg;
        if (mode == 0) {
            arg = -beta * (s_w[m] - m_min);
        } else if (mode == 1) {
            arg = -beta * (log(s_w[m] + eps_log) - log_m_eps);
        } else {
            arg = -beta * (sqrt(s_w[m] + eps_log) - sqrt_m_eps);
        }
        if (arg > -700.0) {
            local_sum_exp += exp(arg);
        }
    }
    double sum_exp = block_reduce_sum(local_sum_exp, s_red, tid);

    double f_beta;
    if (mode == 0) {
        f_beta = m_min - log(sum_exp) / beta;
    } else if (mode == 1) {
        f_beta = log_m_eps - log(sum_exp) / beta;
    } else {
        f_beta = sqrt_m_eps - log(sum_exp) / beta;
    }
    double pen_t = 0.0;

    if (tight_pen > 0.0) {
        if (tid < d * d) {
            int r = tid / d;
            int c = tid % d;
            double acc = 0.0;
            for (int j = 0; j < n; ++j) {
                acc += s_V[j * d + r] * s_V[j * d + c];
            }
            if (r == c) acc -= ((double)n) / ((double)d);
            s_R[tid] = acc;
        }
        __syncthreads();
        double rr = (tid < d * d) ? (s_R[tid] * s_R[tid]) : 0.0;
        double sum_rr = block_reduce_sum(rr, s_red, tid);
        pen_t = 0.5 * tight_pen * sum_rr;
    }

    *out_obj = -f_beta + pen_t;
    *out_min_vol = m_min;

    if (!need_grad) return;

    // Pass 2: accumulate Euclidean gradient of (-f_beta) ONLY on active/near-active subsets
    if (tid < P) s_G[tid] = 0.0;
    __syncthreads();

    double inv_sum_exp = 1.0 / sum_exp;
    double thresh = 1e-18 * sum_exp;

    for (int m = tid; m < M; m += BLOCK_SIZE) {
        double arg;
        if (mode == 0) {
            arg = -beta * (s_w[m] - m_min);
        } else if (mode == 1) {
            arg = -beta * (log(s_w[m] + eps_log) - log_m_eps);
        } else {
            arg = -beta * (sqrt(s_w[m] + eps_log) - sqrt_m_eps);
        }
        if (arg <= -42.0) continue; // exp(-42) < 6e-19
        double e = exp(arg);
        if (e <= thresh) continue;
        double wt = -e * inv_sum_exp; // negative sign because we minimize -f_beta
        if (mode == 1) {
            wt /= (s_w[m] + eps_log);
        } else if (mode == 2) {
            wt /= (2.0 * sqrt(s_w[m] + eps_log));
        }
        const unsigned char* sc = combos + m * d;

        if (d == 3) {
            double a[9], cof[9];
            for (int k = 0; k < 3; ++k) {
                int base = ((int)sc[k]) * 3;
                a[3 * k + 0] = s_V[base + 0];
                a[3 * k + 1] = s_V[base + 1];
                a[3 * k + 2] = s_V[base + 2];
            }
            double det = det3_and_cof(a, cof);
            double fac = wt * 2.0 * det;
            for (int k = 0; k < 3; ++k) {
                int base = ((int)sc[k]) * 3;
                atomicAdd(&s_G[base + 0], fac * cof[3 * k + 0]);
                atomicAdd(&s_G[base + 1], fac * cof[3 * k + 1]);
                atomicAdd(&s_G[base + 2], fac * cof[3 * k + 2]);
            }
        } else if (d == 4) {
            double a[16], cof[16];
            for (int k = 0; k < 4; ++k) {
                int base = ((int)sc[k]) * 4;
                a[4 * k + 0] = s_V[base + 0];
                a[4 * k + 1] = s_V[base + 1];
                a[4 * k + 2] = s_V[base + 2];
                a[4 * k + 3] = s_V[base + 3];
            }
            double det = det4_and_cof(a, cof);
            double fac = wt * 2.0 * det;
            for (int k = 0; k < 4; ++k) {
                int base = ((int)sc[k]) * 4;
                atomicAdd(&s_G[base + 0], fac * cof[4 * k + 0]);
                atomicAdd(&s_G[base + 1], fac * cof[4 * k + 1]);
                atomicAdd(&s_G[base + 2], fac * cof[4 * k + 2]);
                atomicAdd(&s_G[base + 3], fac * cof[4 * k + 3]);
            }
        } else {
            double a[25], dvol[25];
            for (int k = 0; k < 5; ++k) {
                int base = ((int)sc[k]) * 5;
                a[5 * k + 0] = s_V[base + 0];
                a[5 * k + 1] = s_V[base + 1];
                a[5 * k + 2] = s_V[base + 2];
                a[5 * k + 3] = s_V[base + 3];
                a[5 * k + 4] = s_V[base + 4];
            }
            det5_and_dvol(a, dvol);
            for (int k = 0; k < 5; ++k) {
                int base = ((int)sc[k]) * 5;
                atomicAdd(&s_G[base + 0], wt * dvol[5 * k + 0]);
                atomicAdd(&s_G[base + 1], wt * dvol[5 * k + 1]);
                atomicAdd(&s_G[base + 2], wt * dvol[5 * k + 2]);
                atomicAdd(&s_G[base + 3], wt * dvol[5 * k + 3]);
                atomicAdd(&s_G[base + 4], wt * dvol[5 * k + 4]);
            }
        }
    }
    __syncthreads();

    // Add tightness penalty gradient 2 * tight_pen * R @ V
    if (tight_pen > 0.0 && tid < P) {
        int j = tid / d;
        int r = tid % d;
        double acc = 0.0;
        for (int c = 0; c < d; ++c) {
            acc += s_R[r * d + c] * s_V[j * d + c];
        }
        s_G[tid] += 2.0 * tight_pen * acc;
    }
    __syncthreads();

    // Project gradient onto tangent space T_{v_j} S^{d-1}: g_j <- g_j - <g_j, v_j> v_j
    if (tid < n) {
        int base = tid * d;
        double dot = 0.0;
        for (int r = 0; r < d; ++r) {
            dot += s_G[base + r] * s_V[base + r];
        }
        for (int r = 0; r < d; ++r) {
            s_G[base + r] -= dot * s_V[base + r];
        }
    }
    __syncthreads();
}

// Kernel 1: Exact single-point objective & Riemannian gradient evaluator (for CPU/GPU parity tests)
extern "C" __global__ void eval_smooth_min_kernel(
    const double* __restrict__ V_in,
    double* __restrict__ obj_out,
    double* __restrict__ min_vol_out,
    double* __restrict__ grad_out,
    const unsigned char* __restrict__ combos,
    int d,
    int n,
    int M,
    double beta,
    double tight_pen
) {
    __shared__ double s_V[MAX_P];
    __shared__ double s_G[MAX_P];
    __shared__ double s_w[MAX_SUBSETS];
    __shared__ double s_red[BLOCK_SIZE];
    __shared__ double s_R[25];

    int tid = threadIdx.x;
    int bid = blockIdx.x;
    int P = d * n;

    if (tid < P) s_V[tid] = V_in[bid * P + tid];
    __syncthreads();

    // Normalize columns
    if (tid < n) {
        int base = tid * d;
        double ns = 0.0;
        for (int r = 0; r < d; ++r) ns += s_V[base + r] * s_V[base + r];
        double inv = 1.0 / sqrt(ns > 1e-30 ? ns : 1e-30);
        for (int r = 0; r < d; ++r) s_V[base + r] *= inv;
    }
    __syncthreads();

    double obj = 0.0, mv = 0.0;
    eval_obj_and_grad(d, n, M, combos, beta, tight_pen, 0, 1e-12, s_V, s_w, s_G, s_red, s_R, true, &obj, &mv);

    if (tid == 0) {
        obj_out[bid] = obj;
        min_vol_out[bid] = mv;
    }
    if (tid < P) {
        grad_out[bid * P + tid] = s_G[tid];
    }
}

// Kernel 2: Batched multi-stage smooth-min Riemannian L-BFGS on (S^{d-1})^n
// Each block runs one independent restart over all n_stages beta values in 100% shared memory.
extern "C" __global__ void lbfgs_smooth_min_kernel(
    const double* __restrict__ V_init,
    double* __restrict__ V_out,
    double* __restrict__ min_vol_out,
    const unsigned char* __restrict__ combos,
    const double* __restrict__ betas,
    const int* __restrict__ iters_per_stage,
    int n_stages,
    int d,
    int n,
    int M,
    double tight_pen,
    int mode,
    double eps_log
) {
    __shared__ double s_V[MAX_P];
    __shared__ double s_V_try[MAX_P];
    __shared__ double s_V_best[MAX_P];
    __shared__ double s_G[MAX_P];
    __shared__ double s_G_prev[MAX_P];
    __shared__ double s_V_prev[MAX_P];
    __shared__ double s_dir[MAX_P];
    __shared__ double s_q[MAX_P];
    __shared__ double s_S[M_HIST * MAX_P];
    __shared__ double s_Y[M_HIST * MAX_P];
    __shared__ double s_rho[M_HIST];
    __shared__ double s_alpha[M_HIST];
    __shared__ double s_w[MAX_SUBSETS];
    __shared__ double s_red[BLOCK_SIZE];
    __shared__ double s_R[25];

    int tid = threadIdx.x;
    int bid = blockIdx.x;
    int P = d * n;

    if (tid < P) {
        s_V[tid] = V_init[bid * P + tid];
    }
    __syncthreads();

    // Normalize initial columns to unit sphere
    if (tid < n) {
        int base = tid * d;
        double ns = 0.0;
        for (int r = 0; r < d; ++r) ns += s_V[base + r] * s_V[base + r];
        double inv = 1.0 / sqrt(ns > 1e-30 ? ns : 1e-30);
        for (int r = 0; r < d; ++r) s_V[base + r] *= inv;
    }
    __syncthreads();

    if (tid < P) s_V_best[tid] = s_V[tid];
    double best_min_vol = -1.0;
    __syncthreads();

    for (int st = 0; st < n_stages; ++st) {
        double beta = betas[st];
        int max_it = iters_per_stage[st];

        // CRITICAL ring buffer invariant: reset BOTH hist_len and hist_head on every stage switch
        int hist_len = 0;
        int hist_head = 0;
        double gamma_scale = 1.0;

        double cur_obj = 0.0, cur_mv = 0.0;
        eval_obj_and_grad(d, n, M, combos, beta, tight_pen, mode, eps_log, s_V, s_w, s_G, s_red, s_R, true, &cur_obj, &cur_mv);

        if (cur_mv > best_min_vol) {
            best_min_vol = cur_mv;
            if (tid < P) s_V_best[tid] = s_V[tid];
        }
        __syncthreads();

        for (int it = 0; it < max_it; ++it) {
            // Check gradient norm
            double g2_loc = (tid < P) ? (s_G[tid] * s_G[tid]) : 0.0;
            double g_norm = sqrt(block_reduce_sum(g2_loc, s_red, tid));
            if (g_norm < 1e-11) break;

            // Two-loop L-BFGS recursion on s_q -> s_dir
            if (tid < P) s_q[tid] = s_G[tid];
            __syncthreads();

            for (int k = 0; k < hist_len; ++k) {
                int slot = (hist_head - 1 - k + M_HIST) % M_HIST;
                double sq_loc = (tid < P) ? (s_S[slot * MAX_P + tid] * s_q[tid]) : 0.0;
                double sq = block_reduce_sum(sq_loc, s_red, tid);
                double ak = s_rho[slot] * sq;
                if (tid == 0) s_alpha[slot] = ak;
                __syncthreads();
                if (tid < P) s_q[tid] -= ak * s_Y[slot * MAX_P + tid];
                __syncthreads();
            }

            if (tid < P) s_dir[tid] = gamma_scale * s_q[tid];
            __syncthreads();

            for (int k = hist_len - 1; k >= 0; --k) {
                int slot = (hist_head - 1 - k + M_HIST) % M_HIST;
                double yd_loc = (tid < P) ? (s_Y[slot * MAX_P + tid] * s_dir[tid]) : 0.0;
                double yd = block_reduce_sum(yd_loc, s_red, tid);
                double bk = s_rho[slot] * yd;
                double diff = s_alpha[slot] - bk;
                if (tid < P) s_dir[tid] += diff * s_S[slot * MAX_P + tid];
                __syncthreads();
            }

            // Negate for descent and project direction onto tangent space T_{v_j} S^{d-1}
            if (tid < P) s_dir[tid] = -s_dir[tid];
            __syncthreads();
            if (tid < n) {
                int base = tid * d;
                double dot = 0.0;
                for (int r = 0; r < d; ++r) dot += s_dir[base + r] * s_V[base + r];
                for (int r = 0; r < d; ++r) s_dir[base + r] -= dot * s_V[base + r];
            }
            __syncthreads();

            double dg_loc = (tid < P) ? (s_dir[tid] * s_G[tid]) : 0.0;
            double dg = block_reduce_sum(dg_loc, s_red, tid);

            // If not a descent direction, reset L-BFGS ring buffer completely and take steepest descent
            if (dg >= -1e-18 || !(dg == dg)) {
                hist_len = 0;
                hist_head = 0;
                gamma_scale = 1.0;
                if (tid < P) s_dir[tid] = -s_G[tid];
                __syncthreads();
                dg = -(g_norm * g_norm);
            }

            // Cap maximum single-column step norm to <= 0.5 rad for manifold stability
            double d2_loc = (tid < P) ? (s_dir[tid] * s_dir[tid]) : 0.0;
            double d_norm = sqrt(block_reduce_sum(d2_loc, s_red, tid));
            double step = (d_norm > 0.8) ? (0.8 / d_norm) : 1.0;

            bool accepted = false;
            double try_obj = cur_obj;
            double try_mv = cur_mv;

            for (int ls = 0; ls < 16; ++ls) {
                if (tid < P) s_V_try[tid] = s_V[tid] + step * s_dir[tid];
                __syncthreads();
                if (tid < n) {
                    int base = tid * d;
                    double ns = 0.0;
                    for (int r = 0; r < d; ++r) ns += s_V_try[base + r] * s_V_try[base + r];
                    double inv = 1.0 / sqrt(ns > 1e-30 ? ns : 1e-30);
                    for (int r = 0; r < d; ++r) s_V_try[base + r] *= inv;
                }
                __syncthreads();

                eval_obj_and_grad(d, n, M, combos, beta, tight_pen, mode, eps_log, s_V_try, s_w, s_q, s_red, s_R, false, &try_obj, &try_mv);

                if ((try_obj == try_obj) && try_obj < 1e200 && try_obj <= cur_obj + 1e-4 * step * dg) {
                    accepted = true;
                    break;
                }
                step *= 0.5;
            }

            if (!accepted) {
                if (hist_len > 0) {
                    hist_len = 0;
                    hist_head = 0;
                    gamma_scale = 1.0;
                    continue;
                }
                break;
            }

            // Save old V, G and commit new V
            if (tid < P) {
                s_V_prev[tid] = s_V[tid];
                s_G_prev[tid] = s_G[tid];
                s_V[tid] = s_V_try[tid];
            }
            __syncthreads();

            eval_obj_and_grad(d, n, M, combos, beta, tight_pen, mode, eps_log, s_V, s_w, s_G, s_red, s_R, true, &cur_obj, &cur_mv);

            if (cur_mv > best_min_vol) {
                best_min_vol = cur_mv;
                if (tid < P) s_V_best[tid] = s_V[tid];
            }
            __syncthreads();

            // Update L-BFGS curvature pair (s_k, y_k)
            double sk_val = (tid < P) ? (s_V[tid] - s_V_prev[tid]) : 0.0;
            double yk_val = (tid < P) ? (s_G[tid] - s_G_prev[tid]) : 0.0;
            double sy = block_reduce_sum(sk_val * yk_val, s_red, tid);
            double yy = block_reduce_sum(yk_val * yk_val, s_red, tid);
            double ss = block_reduce_sum(sk_val * sk_val, s_red, tid);

            if (sy > 1e-14 * sqrt(ss * yy) && yy > 1e-28 && (sy == sy) && (yy == yy)) {
                int slot = hist_head;
                if (tid < P) {
                    s_S[slot * MAX_P + tid] = sk_val;
                    s_Y[slot * MAX_P + tid] = yk_val;
                }
                if (tid == 0) s_rho[slot] = 1.0 / sy;
                __syncthreads();
                hist_head = (hist_head + 1) % M_HIST;
                if (hist_len < M_HIST) hist_len++;
                gamma_scale = sy / yy;
            } else {
                __syncthreads();
            }
        }
    }

    if (tid == 0) {
        min_vol_out[bid] = best_min_vol;
    }
    if (tid < P) {
        V_out[bid * P + tid] = s_V_best[tid];
    }
}
