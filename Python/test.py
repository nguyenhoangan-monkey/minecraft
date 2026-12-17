import itertools
import math
import numpy as np

# =============================================================================
# TEST 1: Exact Carry-DQI Unitary Simulation (1-Addition Feed-Forward ARX)
# f(x) = ((L1 x + L2 x) mod 2^n) ^ (L3 x) = T
# =============================================================================

def gf2_inv(A):
    """Invert an n x n binary matrix over GF(2), returning None if singular."""
    n = A.shape[0]
    M = np.hstack([A.copy() & 1, np.eye(n, dtype=np.uint8)])
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r, col]:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[[col, piv]] = M[[piv, col]]
        for r in range(n):
            if r != col and M[r, col]:
                M[r] ^= M[col]
    return M[:, n:]

def random_invertible_gf2(n, rng):
    while True:
        A = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
        inv = gf2_inv(A)
        if inv is not None:
            return A, inv

def mat_vec_gf2(A, x_int):
    n = A.shape[0]
    v = np.array([(x_int >> i) & 1 for i in range(n)], dtype=np.uint8)
    out = (A @ v) & 1
    return sum(int(out[i]) << i for i in range(n))

def fwht_normalized(vec):
    """Exact H^{\otimes M} on a length-2^M vector."""
    a = vec.astype(np.float64).copy()
    n = len(a)
    h = 1
    while h < n:
        a = a.reshape(-1, 2, h)
        u = a[:, 0, :].copy()
        v = a[:, 1, :].copy()
        a[:, 0, :] = u + v
        a[:, 1, :] = u - v
        a = a.reshape(n)
        h <<= 1
    return a / math.sqrt(n)

def run_carry_dqi_test(n=12, max_ell=2, seed=42):
    rng = np.random.default_rng(seed)
    while True:
        L1, _ = random_invertible_gf2(n, rng)
        L2, _ = random_invertible_gf2(n, rng)
        L3, _ = random_invertible_gf2(n, rng)
        A = (L1 ^ L2 ^ L3) & 1
        A_inv = gf2_inv(A)
        if A_inv is not None:
            break

    M = n - 1  # number of nontrivial carries c_1 .. c_{n-1}
    mask_n = (1 << n) - 1
    x_star = int(rng.integers(0, 1 << n))
    u_star = mat_vec_gf2(L1, x_star)
    v_star = mat_vec_gf2(L2, x_star)
    T = ((u_star + v_star) & mask_n) ^ mat_vec_gf2(L3, x_star)

    # True carry vector c_star in {0, ..., 2^M - 1}, bit g = c_{g+1}
    c_star = 0
    c_bit = 0
    for g in range(M):
        ug = (u_star >> g) & 1
        vg = (v_star >> g) & 1
        c_next = 1 if (ug + vg + c_bit) >= 2 else 0
        c_star |= (c_next << g)
        c_bit = c_next

    # Eliminate x = x0 ^ P c, where c_pad = (0, c_1, ..., c_{n-1})
    x0 = mat_vec_gf2(A_inv, T)
    P = A_inv[:, 1:]  # shape (n, M)
    U_mat = (L1 @ P) & 1
    V_mat = (L2 @ P) & 1
    u0 = mat_vec_gf2(L1, x0)
    v0 = mat_vec_gf2(L2, x0)

    def row_to_int(row):
        return sum(int(row[i]) << i for i in range(len(row)))

    # Build the 4 Walsh masks (mask_int, sign_bit) for each carry gate g
    gates = []
    for g in range(M):
        cg_next = 1 << g
        cg_prev = 0 if g == 0 else (1 << (g - 1))
        ur = row_to_int(U_mat[g])
        vr = row_to_int(V_mat[g])
        u0g = (u0 >> g) & 1
        v0g = (v0 >> g) & 1
        four = [
            (cg_next ^ ur, u0g),
            (cg_next ^ vr, v0g),
            (cg_next ^ cg_prev, 0),
            (cg_next ^ ur ^ vr ^ cg_prev, u0g ^ v0g ^ 1),
        ]
        # Verify exact Maj Walsh identity at true carries c_star
        s_val = sum(
            (1 if (((m & c_star).bit_count() ^ b) & 1) == 0 else -1)
            for m, b in four
        )
        assert s_val == 2, f"Walsh check failed at gate {g}: {s_val}"
        gates.append(four)

    print(f"=== TEST 1: Carry-DQI (n={n}, M={M}, baseline 2^-n = {2**-n:.6e}) ===")
    for ell in range(max_ell + 1):
        Z_ell = sum(math.comb(M, k) for k in range(ell + 1))
        norm = math.sqrt(Z_ell)

        # Honest unitary decoder D(s): maps syndrome s -> first (min-weight) alpha
        decoded_amp = np.zeros(1 << M, dtype=np.float64)  # r = 0 branch
        claimed = np.zeros(1 << M, dtype=bool)
        total_patterns = 0
        collisions = 0

        for k in range(ell + 1):
            amp_mag = (0.5 ** k) / norm
            for comb in itertools.combinations(range(M), k):
                for choices in itertools.product(range(4), repeat=k):
                    total_patterns += 1
                    syn = 0
                    par = 0
                    for g, r in zip(comb, choices):
                        m, b = gates[g][r]
                        syn ^= m
                        par ^= b
                    signed_amp = amp_mag if (par == 0) else -amp_mag
                    if not claimed[syn]:
                        claimed[syn] = True
                        decoded_amp[syn] = signed_amp
                    else:
                        collisions += 1

        p_r0 = float(np.sum(decoded_amp ** 2))  # uncomputation success prob
        psi_x = fwht_normalized(decoded_amp)
        p_exact = float(psi_x[c_star] ** 2)     # joint P(r=0 and c=c*)
        p_ideal = Z_ell / (2 ** M)
        amp_gain = math.sqrt(p_exact / (2 ** -n))
        print(
            f"  ell={ell} (rho={ell/M:.3f}): patterns={total_patterns:5d}, "
            f"collisions={collisions:4d}, P(r=0)={p_r0:.4f}, "
            f"P(c*)={p_exact:.5e} (ideal={p_ideal:.5e}), "
            f"Grover amp gain={amp_gain:.2f}x"
        )

# =============================================================================
# TEST 2: Gray-Aligned W vs Modular Multiplication MPO Schmidt Spectrum
# =============================================================================

def bitrev(x, n):
    y = 0
    for i in range(n):
        if (x >> i) & 1:
            y |= 1 << (n - 1 - i)
    return y

def operator_schmidt_values(U, n):
    """Exact operator Schmidt singular values across the middle cut [0..n/2-1]|[n/2..n-1]."""
    m = n // 2
    d = 1 << m
    T = U.reshape(d, d, d, d).transpose(0, 2, 1, 3).reshape(d * d, d * d)
    sv = np.linalg.svd(T, compute_uv=False)
    return sv / np.linalg.norm(sv)

def run_mpo_and_gray_test(n=8):
    N = 1 << n
    idx = np.arange(N)
    # QFT and Walsh-Hadamard
    QFT = np.exp(2j * np.pi * np.outer(idx, idx) / N) / math.sqrt(N)
    pop = np.array([bin(i).count("1") for i in range(N)])
    H = ((-1.0) ** pop[np.bitwise_and.outer(idx, idx)]) / math.sqrt(N)

    # BitRev and Gray permutation matrices
    rev_idx = np.array([bitrev(i, n) for i in range(N)])
    gray_idx = idx ^ (idx >> 1)

    # W = BitRev @ QFT @ H @ P_Gray (peaked on exact diagonal)
    V = QFT[rev_idx, :] @ H
    W = V[:, gray_idx]

    diag_mass = np.mean(np.abs(np.diag(W)) ** 2)
    ipr = np.mean(np.sum(np.abs(W) ** 4, axis=0))

    # Modular multiplication by odd constant (truncated kMix1)
    kMix1_n = 0xbf58476d1ce4e5b9 & (N - 1)
    P_mul = np.zeros((N, N), dtype=np.complex128)
    for x in range(N):
        P_mul[(x * kMix1_n) & (N - 1), x] = 1.0

    sv_W = operator_schmidt_values(W, n)
    sv_mul = operator_schmidt_values(P_mul, n)
    eff_rank_W = int(np.sum(sv_W > 1e-4))
    eff_rank_mul = int(np.sum(sv_mul > 1e-4))

    print(f"\n=== TEST 2: Gray-Aligned W vs *kMix1 MPO Spectrum (n={n}, N={N}) ===")
    print(f"  Mean |W_uu|^2 = {diag_mass:.5f}  (theory (1/2+1/pi)^n ~ {(0.5+1/math.pi)**n:.5f}, random = {1/N:.5f})")
    print(f"  Effective column support (1/IPR) = {1/ipr:.2f}  (theory (4/3)^n ~ {(4/3)**n:.2f})")
    print(f"  MPO Schmidt rank (>1e-4): W (area-law) = {eff_rank_W},  *kMix1 (volume-law) = {eff_rank_mul} (max {2**(n//2)})")
    print(f"  Top 6 Schmidt values of W:     {np.round(sv_W[:6], 4)}")
    print(f"  Top 6 Schmidt values of *kMix1:{np.round(sv_mul[:6], 4)}")

# =============================================================================
# TEST 3: Exact 64-bit Draper Linearization & Mod-2^36 Decoupling
# =============================================================================

MASK64 = (1 << 64) - 1
K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl64(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def next64(lo, hi):
    res = (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl64(h, 28)
    return res, lo2, hi2

def sext32(x):
    return x | (0xFFFFFFFF00000000 if (x & 0x80000000) else 0)

def run_decoration_seed_checks(trials=1000, seed=7):
    rng = np.random.default_rng(seed)
    for _ in range(trials):
        ws = int(rng.integers(0, 1 << 63)) | (int(rng.integers(0, 2)) << 63)
        cx = int(rng.integers(0, 1 << 32))
        cz = int(rng.integers(0, 1 << 32))
        s = ws ^ K_SILVER
        lo, hi = mix64(s), mix64((s + K_GOLDEN) & MASK64)
        r0, lo, hi = next64(lo, hi)
        r1, lo, hi = next64(lo, hi)
        r2, lo, hi = next64(lo, hi)
        r3, lo, hi = next64(lo, hi)

        a_hi, a_lo = r0 >> 32, r1 >> 32
        b_hi, b_lo = r2 >> 32, r3 >> 32
        a = (((sext32(a_hi) << 32) + sext32(a_lo)) & MASK64) | 1
        b = (((sext32(b_hi) << 32) + sext32(b_lo)) & MASK64) | 1
        T = ((16 * cx * a + 16 * cz * b) & MASK64) ^ ws

        # Identity 1: exact carry-free integer form of T ^ ws
        xor_lin = T + sum((1 if ((T >> j) & 1) == 0 else -1) * (1 << j) * ((ws >> j) & 1) for j in range(64))
        assert xor_lin == (T ^ ws)

        # Identity 2: mod 2^36 decoupling (r0, r2, and signExtend borrows vanish)
        mask36 = (1 << 36) - 1
        T_mod36 = ((16 * cx * (a_lo | 1) + 16 * cz * (b_lo | 1)) ^ ws) & mask36
        assert T_mod36 == (T & mask36)

    print(f"\n=== TEST 3: Exact 64-bit decorationSeed Identities ({trials} random trials) ===")
    print("  [PASS] Carry-free T ^ S integer linearization verified identically.")
    print("  [PASS] Mod-2^36 decoupling (calls 1 & 3 + signExtend vanish) verified identically.")

if __name__ == "__main__":
    run_carry_dqi_test(n=12, max_ell=2)
    run_mpo_and_gray_test(n=8)
    run_decoration_seed_checks()
