#!/usr/bin/env python3
"""
Empirical Cyclic / Walsh Fourier transfer benchmark for scaled n-bit toy `decorationSeed`.

Dependencies: Python 3.10+ stdlib + NumPy only.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import math
import time
from typing import Iterable

import numpy as np

# Exact 64-bit reference constants (from Minecraft.Reference)
REF_KSILVER_64 = 0x6A09E667F3BCC909
REF_KGOLDEN_64 = 0x9E3779B97F4A7C15
REF_KMIX1_64 = 0xBF58476D1CE4E5B9
REF_KMIX2_64 = 0x94D049BB133111EB

# Independent 64-bit alternate constants (SHA-256 / Stafford / PCG family)
ALT_KSILVER_64 = 0xBB67AE8584CAA73B
ALT_KGOLDEN_64 = 0x3C6EF372FE94F82B
ALT_KMIX1_64 = 0xD6E8FEB86659FD93
ALT_KMIX2_64 = 0xA24BAED4963EE407


@dataclass(frozen=True)
class ToyParams:
    name: str
    n: int
    k_silver: int
    k_golden: int
    k_mix1: int
    k_mix2: int
    mix_r1: int
    mix_r2: int
    mix_r3: int
    rot_res: int
    rot_lo: int
    shl_h: int
    rot_hi: int


def _scale_shift(num64: int, n: int) -> int:
    return max(1, min(n - 1, int(round(n * num64 / 64.0))))


def _scale_odd_const(c64: int, n: int) -> int:
    mask = (1 << n) - 1
    return ((c64 >> (64 - n)) | 1) & mask


def make_params(n: int, variant: str) -> ToyParams:
    assert n >= 4 and n % 2 == 0, f"n must be even and >= 4, got {n}"
    if variant == "SetA_Ref":
        return ToyParams(
            name=variant,
            n=n,
            k_silver=_scale_odd_const(REF_KSILVER_64, n),
            k_golden=_scale_odd_const(REF_KGOLDEN_64, n),
            k_mix1=_scale_odd_const(REF_KMIX1_64, n),
            k_mix2=_scale_odd_const(REF_KMIX2_64, n),
            mix_r1=_scale_shift(30, n),
            mix_r2=_scale_shift(27, n),
            mix_r3=_scale_shift(31, n),
            rot_res=_scale_shift(17, n),
            rot_lo=_scale_shift(49, n),
            shl_h=_scale_shift(21, n),
            rot_hi=_scale_shift(28, n),
        )
    if variant == "SetB_Alt":
        return ToyParams(
            name=variant,
            n=n,
            k_silver=_scale_odd_const(ALT_KSILVER_64, n),
            k_golden=_scale_odd_const(ALT_KGOLDEN_64, n),
            k_mix1=_scale_odd_const(ALT_KMIX1_64, n),
            k_mix2=_scale_odd_const(ALT_KMIX2_64, n),
            mix_r1=_scale_shift(23, n),
            mix_r2=_scale_shift(35, n),
            mix_r3=_scale_shift(25, n),
            rot_res=_scale_shift(11, n),
            rot_lo=_scale_shift(41, n),
            shl_h=_scale_shift(15, n),
            rot_hi=_scale_shift(39, n),
        )
    raise ValueError(f"Unknown parameter variant: {variant}")


def v2_int(x: int, n: int) -> int:
    if x == 0:
        return n
    return (x & -x).bit_length() - 1


def hw_int(x: int) -> int:
    return int(x).bit_count()


def exact_leak_bits(cx: int, cz: int, n: int, k: int) -> int:
    """Exact number of deterministic low bits of X = 2^k * (cx * a + cz * b) with odd a, b."""
    cx_m = cx & ((1 << n) - 1)
    cz_m = cz & ((1 << n) - 1)
    if cx_m == 0 and cz_m == 0:
        return n
    m = min(v2_int(cx_m, n), v2_int(cz_m, n))
    return min(n, k + m + 1)


# ---------------------------------------------------------------------------
# Vectorized n-bit toy primitives (uint64, overflow-free for all n <= 24)
# ---------------------------------------------------------------------------

def rotl_vec(x: np.ndarray, r: int, n: int) -> np.ndarray:
    mask = np.uint64((1 << n) - 1)
    r64 = np.uint64(r)
    nr64 = np.uint64(n - r)
    return ((x << r64) | (x >> nr64)) & mask


def toy_mix(x: np.ndarray, n: int, p: ToyParams) -> np.ndarray:
    mask = np.uint64((1 << n) - 1)
    y = ((x ^ (x >> np.uint64(p.mix_r1))) * np.uint64(p.k_mix1)) & mask
    y = ((y ^ (y >> np.uint64(p.mix_r2))) * np.uint64(p.k_mix2)) & mask
    y = (y ^ (y >> np.uint64(p.mix_r3))) & mask
    return y


def toy_xset_seed(w: np.ndarray, n: int, p: ToyParams) -> tuple[np.ndarray, np.ndarray]:
    mask = np.uint64((1 << n) - 1)
    s = (w ^ np.uint64(p.k_silver)) & mask
    lo = toy_mix(s, n, p)
    hi = toy_mix((s + np.uint64(p.k_golden)) & mask, n, p)
    return lo, hi


def toy_next_n(
    lo: np.ndarray, hi: np.ndarray, n: int, p: ToyParams
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    mask = np.uint64((1 << n) - 1)
    res = (rotl_vec((lo + hi) & mask, p.rot_res, n) + lo) & mask
    h = lo ^ hi
    new_lo = (rotl_vec(lo, p.rot_lo, n) ^ h ^ ((h << np.uint64(p.shl_h)) & mask)) & mask
    new_hi = rotl_vec(h, p.rot_hi, n)
    return res, new_lo, new_hi


def toy_next_long_j(
    lo: np.ndarray, hi: np.ndarray, n: int, p: ToyParams
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    half = n // 2
    mask = np.uint64((1 << n) - 1)
    half_mask = np.uint64((1 << half) - 1)
    z0, lo, hi = toy_next_n(lo, hi, n, p)
    z1, lo, hi = toy_next_n(lo, hi, n, p)
    hi_h = (z0 >> np.uint64(half)) & half_mask
    lo_h = (z1 >> np.uint64(half)) & half_mask
    # Sign-extend lo_h from `half` bits to `n` bits mod 2^n:
    # if bit (half - 1) is 1, add (2^n - 2^half) = (half_mask << half).
    sign_bit = (lo_h >> np.uint64(half - 1)) & np.uint64(1)
    sign_ext = sign_bit * (half_mask << np.uint64(half))
    val = ((hi_h << np.uint64(half)) + lo_h + sign_ext) & mask
    return val, lo, hi


def toy_outer_decor(
    lo: np.ndarray, hi: np.ndarray, cx: int, cz: int, n: int, k: int, p: ToyParams
) -> np.ndarray:
    mask = np.uint64((1 << n) - 1)
    a, lo, hi = toy_next_long_j(lo, hi, n, p)
    a = a | np.uint64(1)
    b, lo, hi = toy_next_long_j(lo, hi, n, p)
    b = b | np.uint64(1)
    scale = np.uint64(1 << k)
    term_x = (scale * np.uint64(cx & ((1 << n) - 1)) * a) & mask
    term_z = (scale * np.uint64(cz & ((1 << n) - 1)) * b) & mask
    return (term_x + term_z) & mask


def toy_decoration_seed(
    w: np.ndarray, cx: int, cz: int, n: int, k: int, p: ToyParams
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Returns (d, X, lo0, hi0) where d = X ^ w."""
    lo0, hi0 = toy_xset_seed(w, n, p)
    x_val = toy_outer_decor(lo0, hi0, cx, cz, n, k, p)
    return (x_val ^ w), x_val, lo0, hi0


# ---------------------------------------------------------------------------
# Pure-NumPy vectorized in-place FWHT and LUT helpers
# ---------------------------------------------------------------------------

def fwht_inplace(a: np.ndarray) -> np.ndarray:
    """In-place unnormalized Walsh-Hadamard transform along the last axis (length 2^n)."""
    n_len = a.shape[-1]
    assert n_len > 0 and (n_len & (n_len - 1)) == 0
    h = 1
    prefix = a.shape[:-1]
    while h < n_len:
        v = a.reshape(prefix + (n_len // (2 * h), 2, h))
        x = v[..., 0, :].copy()
        y = v[..., 1, :]
        v[..., 0, :] = x + y
        v[..., 1, :] = x - y
        h <<= 1
    return a


def make_parity_lut(n: int) -> np.ndarray:
    """Returns int8 array of length 2^n with lut[x] = (-1)^{popcount(x)}."""
    lut = np.ones(1, dtype=np.int8)
    for _ in range(n):
        lut = np.concatenate((lut, -lut))
    return lut


def make_twiddle_lut(n: int) -> np.ndarray:
    """Returns complex128 array of length 2^n with lut[x] = exp(2*pi*i*x / 2^n)."""
    n_len = 1 << n
    return np.exp((2j * math.pi / n_len) * np.arange(n_len, dtype=np.float64))


def random_leaked_map(rng: np.random.Generator, n: int, k: int) -> np.ndarray:
    """Random map f : Z/2^nZ -> Z/2^nZ constrained to f(w) % 2^k == w % 2^k."""
    n_len = 1 << n
    w = np.arange(n_len, dtype=np.uint64)
    if k == 0:
        return rng.integers(0, n_len, size=n_len, dtype=np.uint64)
    high = rng.integers(0, 1 << (n - k), size=n_len, dtype=np.uint64)
    low_mask = np.uint64((1 << k) - 1)
    return (high << np.uint64(k)) | (w & low_mask)


def random_bijection(rng: np.random.Generator, n: int) -> np.ndarray:
    return rng.permutation(1 << n).astype(np.uint64)


# ---------------------------------------------------------------------------
# Theoretical random-map extreme-value bounds (distinct real vs. complex)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TheoBound:
    complex_bound: float
    real_bound: float
    m_complex: int
    m_real: int
    note: str

    @property
    def ceiling(self) -> float:
        return max(self.complex_bound, self.real_bound)


def theo_bound_full_matrix(basis: str, n: int, k_excl: int) -> TheoBound:
    """
    Theoretical extreme-value floor for non-trivial entries of a full N x N transfer matrix
    after excluding the 2^{k_excl} trivial leaked rows.
    Complex entries (M_c distinct up to conjugation): sqrt(ln(M_c) / N).
    Real entries (M_r distinct): sqrt(2 * ln(M_r) / N).
    """
    n_len = 1 << n
    k_rows = 1 << k_excl if k_excl > 0 else 1
    active_rows = n_len - k_rows
    if active_rows <= 0:
        return TheoBound(0.0, 0.0, 0, 0, "no active rows")

    if basis == "WW":
        m_r = active_rows * n_len
        b_r = math.sqrt(2.0 * math.log(max(m_r, 2)) / n_len)
        return TheoBound(0.0, b_r, 0, m_r, "real")

    if basis == "WC":
        # Columns alpha = 0 and alpha = N/2 are real-valued; alpha in 1..N/2-1 are complex pairs.
        m_r = active_rows * 2
        m_c = active_rows * (n_len // 2 - 1)
        b_r = math.sqrt(2.0 * math.log(max(m_r, 2)) / n_len)
        b_c = math.sqrt(math.log(max(m_c, 2)) / n_len) if m_c > 1 else 0.0
        note = "real cols alpha in {0,N/2} dominate" if b_r > b_c else "complex bulk"
        return TheoBound(b_c, b_r, m_c, m_r, note)

    if basis in ("CC", "CW"):
        # If k_excl == 0, gamma = N/2 is an active real-valued row.
        if k_excl == 0:
            m_r = n_len
            m_c = ((active_rows - 1) // 2) * n_len
            b_r = math.sqrt(2.0 * math.log(max(m_r, 2)) / n_len)
            b_c = math.sqrt(math.log(max(m_c, 2)) / n_len) if m_c > 1 else 0.0
            note = "real row gamma=N/2 active"
            return TheoBound(b_c, b_r, m_c, m_r, note)
        m_c = (active_rows // 2) * n_len
        b_c = math.sqrt(math.log(max(m_c, 2)) / n_len) if m_c > 1 else 0.0
        return TheoBound(b_c, 0.0, m_c, 0, "complex (gamma=N/2 in leak)")

    raise ValueError(basis)


def theo_bound_subset(basis: str, n: int, rows: list[int]) -> TheoBound:
    """Theoretical extreme-value floor for a streamed subset of output frequencies."""
    n_len = 1 << n
    half = n_len // 2
    if not rows:
        return TheoBound(0.0, 0.0, 0, 0, "empty")
    if basis == "WW":
        m_r = len(rows) * n_len
        return TheoBound(0.0, math.sqrt(2.0 * math.log(max(m_r, 2)) / n_len), 0, m_r, "real")
    if basis == "WC":
        m_r = len(rows) * 2
        m_c = len(rows) * (half - 1)
        b_r = math.sqrt(2.0 * math.log(max(m_r, 2)) / n_len)
        b_c = math.sqrt(math.log(max(m_c, 2)) / n_len) if m_c > 1 else 0.0
        note = "real cols {0,N/2}" if b_r > b_c else "complex"
        return TheoBound(b_c, b_r, m_c, m_r, note)
    if basis in ("CC", "CW"):
        n_real_rows = sum(1 for g in rows if g == 0 or g == half)
        # Count distinct conjugate pairs among complex rows
        seen = set()
        for g in rows:
            if g != 0 and g != half:
                seen.add(min(g, n_len - g))
        m_r = n_real_rows * n_len
        m_c = len(seen) * n_len
        b_r = math.sqrt(2.0 * math.log(max(m_r, 2)) / n_len) if m_r > 0 else 0.0
        b_c = math.sqrt(math.log(max(m_c, 2)) / n_len) if m_c > 0 else 0.0
        note = "includes real row" if m_r > 0 else "complex"
        return TheoBound(b_c, b_r, m_c, m_r, note)
    raise ValueError(basis)


# ---------------------------------------------------------------------------
# Sanity checks (Section 1)
# ---------------------------------------------------------------------------

def run_sanity_checks(n_test: int, k_test: int) -> None:
    print("=" * 92)
    print(f"SECTION 0: SANITY CHECKS (n={n_test}, k={k_test}, plus exact 2-bit / 3-bit sign check)")
    print("=" * 92)
    t0 = time.perf_counter()

    # 1. Exact 2-bit and 3-bit sign-convention verification against brute-force sum
    for n_small in (2, 3):
        n_len = 1 << n_small
        mask = n_len - 1
        w = np.arange(n_len, dtype=np.uint64)
        # Non-symmetric nonlinear map + pure translation map
        f_nl = ((w * w + np.uint64(1)) ^ (w >> np.uint64(1))) & np.uint64(mask)
        c_shift = 3 & mask
        f_tr = (w + np.uint64(c_shift)) & np.uint64(mask)
        tw = make_twiddle_lut(n_small)
        for gamma in range(n_len):
            row_fft = np.fft.fft(tw[(gamma * f_nl) & mask]) / n_len
            for alpha in range(n_len):
                exact = sum(
                    np.exp(2j * math.pi * (gamma * int(f_nl[x]) - alpha * x) / n_len)
                    for x in range(n_len)
                ) / n_len
                assert abs(row_fft[alpha] - exact) < 1e-13, f"Sign mismatch at n={n_small}"
            tr_fft = np.fft.fft(tw[(gamma * f_tr) & mask]) / n_len
            expected_phase = np.exp(2j * math.pi * gamma * c_shift / n_len)
            for alpha in range(n_len):
                target = expected_phase if alpha == gamma else 0.0 + 0.0j
                assert abs(tr_fft[alpha] - target) < 1e-13, "Shift phase mismatch"
    print("  [PASS] 2-bit & 3-bit exact ccCoeff sign convention matches E_w[exp(2pi i (gamma*f(w) - alpha*w) / 2^n)].")

    # 2. Bijection of mix, exact algebraic leak, and Row Parseval across all 4 bases
    n_len = 1 << n_test
    mask = n_len - 1
    w = np.arange(n_len, dtype=np.uint64)
    tw = make_twiddle_lut(n_test)
    plut = make_parity_lut(n_test)

    for variant in ("SetA_Ref", "SetB_Alt"):
        p = make_params(n_test, variant)
        mx = toy_mix(w, n_test, p)
        assert np.unique(mx).size == n_len, f"mix not bijective for {variant} at n={n_test}"

        for cx, cz in ((1, 0), (1, 1), (4, 1)):
            d, x_val, _, _ = toy_decoration_seed(w, cx, cz, n_test, k_test, p)
            # Exact k-bit leak
            k_mask = np.uint64((1 << k_test) - 1)
            assert np.all((d & k_mask) == (w & k_mask)), "k-bit leak failed"
            # Exact (k+1)-th bit oddness leak check
            k_eff = exact_leak_bits(cx, cz, n_test, k_test)
            ke_mask = np.uint64((1 << k_eff) - 1)
            expected_x_low = np.uint64((((cx + cz) & 1) << k_test) & int(ke_mask)) if (cx | cz) else np.uint64(0)
            if (cx & 1) or (cz & 1):
                assert np.all((x_val & ke_mask) == expected_x_low), "k_eff parity lock failed"

        # Row Parseval on test rows for all 4 bases
        d, _, _, _ = toy_decoration_seed(w, 1, 1, n_test, k_test, p)
        test_freqs = [0, 1, 3, (1 << (n_test - k_test - 1)), (1 << (n_test - 1)) - 1, 1 << (n_test - 1)]
        for f_out in test_freqs:
            f_out &= mask
            # CC
            row_c = tw[(f_out * d) & mask]
            cc_row = np.fft.fft(row_c) / n_len
            assert abs(float(np.sum(np.abs(cc_row) ** 2)) - 1.0) < 1e-11, "CC Row Parseval failed"
            # CW
            cw_row = fwht_inplace(row_c.copy()) / n_len
            assert abs(float(np.sum(np.abs(cw_row) ** 2)) - 1.0) < 1e-11, "CW Row Parseval failed"
            # WC
            row_w = plut[f_out & d].astype(np.float64)
            wc_row = np.fft.fft(row_w) / n_len
            assert abs(float(np.sum(np.abs(wc_row) ** 2)) - 1.0) < 1e-11, "WC Row Parseval failed"
            # WW
            ww_row = fwht_inplace(row_w.copy()) / n_len
            assert abs(float(np.sum(ww_row * ww_row)) - 1.0) < 1e-11, "WW Row Parseval failed"

    print(f"  [PASS] mix bijection, exact k-bit & k_eff-bit leak, and 4-basis Row Parseval == 1.0 ({time.perf_counter() - t0:.2f}s).")


def print_param_table(ns: Iterable[int]) -> None:
    print("\n" + "=" * 92)
    print("TOY PARAMETER TABLE")
    print("=" * 92)
    hdr = (
        f"{'n':>3} {'Set':<9} {'kSilver':>10} {'kGolden':>10} {'kMix1':>10} {'kMix2':>10} "
        f"{'mix(r1,r2,r3)':>14} {'next(res,lo,shl,hi)':>20}"
    )
    print(hdr)
    print("-" * len(hdr))
    for n in ns:
        hex_w = 2 + (n + 3) // 4
        for variant in ("SetA_Ref", "SetB_Alt"):
            p = make_params(n, variant)
            k_sil = format(p.k_silver, f"#0{hex_w}x")
            k_gld = format(p.k_golden, f"#0{hex_w}x")
            k_m1 = format(p.k_mix1, f"#0{hex_w}x")
            k_m2 = format(p.k_mix2, f"#0{hex_w}x")
            print(
                f"{n:>3} {p.name:<9} {k_sil:>10} {k_gld:>10} {k_m1:>10} {k_m2:>10} "
                f"{str((p.mix_r1, p.mix_r2, p.mix_r3)):>14} "
                f"{str((p.rot_res, p.rot_lo, p.shl_h, p.rot_hi)):>20}"
            )


# ---------------------------------------------------------------------------
# Regime 1: Exhaustive 4-basis scan (batched row streaming -> low peak MiB)
# ---------------------------------------------------------------------------

@dataclass
class BasisScanResult:
    basis: str
    leak_ctrl_max: float
    bias_col_max: float
    diag_max: float
    offleak_k_max: float
    offleak_keff_max: float
    top5_keff: list[tuple[float, int, int]]  # (|T|, freq_out, freq_in)
    real_slice_max: float
    peak_mib: float


def _update_top_k(
    top: list[tuple[float, int, int]],
    mags: np.ndarray,
    row_ids: np.ndarray,
    col_offset: int = 0,
    k_top: int = 5,
) -> list[tuple[float, int, int]]:
    flat = mags.ravel()
    if flat.size == 0:
        return top
    k_take = min(k_top, flat.size)
    idx = np.argpartition(flat, -k_take)[-k_take:]
    ncols = mags.shape[1]
    for flat_i in idx:
        val = float(flat[flat_i])
        r = int(row_ids[flat_i // ncols])
        c = int((flat_i % ncols) + col_offset)
        top.append((val, r, c))
    top.sort(key=lambda t: t[0], reverse=True)
    return top[:k_top]


def scan_exhaustive_one_basis(
    f: np.ndarray,
    n: int,
    k_leak: int,
    k_eff: int,
    basis: str,
    tw: np.ndarray,
    plut: np.ndarray,
    batch_rows: int = 256,
) -> BasisScanResult:
    """
    Exhaustively scans all N x N entries of one basis in cache-friendly row batches,
    never allocating the full N x N matrix in RAM.
    """
    n_len = 1 << n
    mask = n_len - 1
    half = n_len // 2
    step_k = 1 << (n - k_leak) if k_leak > 0 else n_len
    step_keff = 1 << (n - k_eff) if k_eff > 0 else n_len
    lim_k = (1 << k_leak) if k_leak > 0 else 1
    lim_keff = (1 << k_eff) if k_eff > 0 else 1

    leak_ctrl_max = 0.0
    bias_col_max = 0.0
    diag_max = 0.0
    offleak_k_max = 0.0
    offleak_keff_max = 0.0
    real_slice_max = 0.0
    top5: list[tuple[float, int, int]] = []

    if basis in ("CC", "CW"):
        # Conjugate symmetry: |T(N - gamma, alpha)| == |T(gamma, -alpha)| (CC) or |T(gamma, alpha)| (CW).
        # Scanning gamma in [0 .. N/2] visits every distinct magnitude exactly once.
        all_rows = np.arange(half + 1, dtype=np.int64)
        peak_mib = (min(batch_rows, half + 1) * n_len * 16 * 2.0) / (1024.0 ** 2)
    else:
        all_rows = np.arange(n_len, dtype=np.int64)
        bytes_per = 16 if basis == "WC" else 8
        peak_mib = (min(batch_rows, n_len) * n_len * bytes_per * 2.0) / (1024.0 ** 2)

    f_i64 = f.astype(np.int64, copy=False)

    for start in range(0, all_rows.size, batch_rows):
        rows_id = all_rows[start : start + batch_rows]
        if basis == "CC":
            idx = (rows_id[:, None] * f_i64[None, :]) & mask
            mat = tw[idx]
            spec = np.fft.fft(mat, axis=1)
            mags = np.abs(spec) * (1.0 / n_len)
            del mat, spec
        elif basis == "CW":
            idx = (rows_id[:, None] * f_i64[None, :]) & mask
            mat = tw[idx].copy()
            fwht_inplace(mat)
            mags = np.abs(mat) * (1.0 / n_len)
            del mat
        elif basis == "WC":
            mat = plut[rows_id[:, None] & f_i64[None, :]].astype(np.float64)
            spec = np.fft.rfft(mat, axis=1)
            mags = np.abs(spec) * (1.0 / n_len)  # columns 0 .. N/2
            del mat, spec
        elif basis == "WW":
            mat = plut[rows_id[:, None] & f_i64[None, :]].astype(np.float64)
            fwht_inplace(mat)
            mags = np.abs(mat) * (1.0 / n_len)
            del mat
        else:
            raise ValueError(basis)

        # Classify rows into trivial leak (k), extended leak (k_eff), and non-trivial
        if basis in ("CC", "CW"):
            is_zero = rows_id == 0
            is_leak_k = (rows_id % step_k == 0) if k_leak > 0 else is_zero
            is_leak_keff = (rows_id % step_keff == 0) if k_eff > 0 else is_zero
        else:
            is_zero = rows_id == 0
            is_leak_k = rows_id < lim_k
            is_leak_keff = rows_id < lim_keff

        # Positive control: max |T| on the non-zero leaked block
        ctrl_mask = is_leak_k & (~is_zero)
        if np.any(ctrl_mask):
            leak_ctrl_max = max(leak_ctrl_max, float(np.max(mags[ctrl_mask])))

        # Non-trivial under k-bit exclusion
        nt_k = ~is_leak_k
        if np.any(nt_k):
            offleak_k_max = max(offleak_k_max, float(np.max(mags[nt_k])))

        # Non-trivial under k_eff-bit exclusion
        nt_keff = ~is_leak_keff
        if np.any(nt_keff):
            sub_rows = rows_id[nt_keff]
            sub_mags = mags[nt_keff]
            offleak_keff_max = max(offleak_keff_max, float(np.max(sub_mags)))
            bias_col_max = max(bias_col_max, float(np.max(sub_mags[:, 0])))
            # Diagonal entry for each row
            if basis == "WC":
                # rfft only holds cols 0..N/2; |T(v, v)| == |T(v, N - v)| for v > N/2
                diag_cols = np.where(sub_rows <= half, sub_rows, n_len - sub_rows)
                diag_vals = sub_mags[np.arange(sub_rows.size), diag_cols]
                # Real columns alpha in {0, N/2}
                real_slice_max = max(
                    real_slice_max,
                    float(np.max(sub_mags[:, 0])),
                    float(np.max(sub_mags[:, half])),
                )
            else:
                diag_vals = sub_mags[np.arange(sub_rows.size), sub_rows]
                if basis in ("CC", "CW"):
                    nyq = sub_rows == half
                    if np.any(nyq):
                        real_slice_max = max(real_slice_max, float(np.max(sub_mags[nyq])))
                elif basis == "WW":
                    real_slice_max = max(real_slice_max, float(np.max(sub_mags)))
            diag_max = max(diag_max, float(np.max(diag_vals)))
            top5 = _update_top_k(top5, sub_mags, sub_rows, col_offset=0, k_top=5)

    return BasisScanResult(
        basis=basis,
        leak_ctrl_max=leak_ctrl_max,
        bias_col_max=bias_col_max,
        diag_max=diag_max,
        offleak_k_max=offleak_k_max,
        offleak_keff_max=offleak_keff_max,
        top5_keff=top5,
        real_slice_max=real_slice_max,
        peak_mib=peak_mib,
    )


def run_regime1(n: int, k: int, rng: np.random.Generator, n_nulls: int = 5) -> None:
    print("\n" + "=" * 92)
    print(f"REGIME 1: EXHAUSTIVE ALL-4-BASES SCAN AT n={n} (N={1 << n}), k={k}")
    print("=" * 92)
    t0 = time.perf_counter()
    n_len = 1 << n
    w = np.arange(n_len, dtype=np.uint64)
    tw = make_twiddle_lut(n)
    plut = make_parity_lut(n)
    bases = ("CC", "WW", "CW", "WC")
    peak_mib = 0.0

    # 1. Empirical null baseline: 5 random k-leaked maps (evaluated with k_eff = k + 1 and k)
    null_k: dict[str, list[float]] = {b: [] for b in bases}
    null_k1: dict[str, list[float]] = {b: [] for b in bases}
    for _ in range(n_nulls):
        f_null = random_leaked_map(rng, n, k)
        for b in bases:
            res = scan_exhaustive_one_basis(f_null, n, k, k + 1, b, tw, plut)
            null_k[b].append(res.offleak_k_max)
            null_k1[b].append(res.offleak_keff_max)
            peak_mib = max(peak_mib, res.peak_mib)

    # 2. Empirical null baseline for mix: 5 random bijections (k = 0)
    null_bij: dict[str, list[float]] = {b: [] for b in bases}
    for _ in range(n_nulls):
        f_bij = random_bijection(rng, n)
        for b in bases:
            res = scan_exhaustive_one_basis(f_bij, n, 0, 0, b, tw, plut)
            null_bij[b].append(res.offleak_keff_max)
            peak_mib = max(peak_mib, res.peak_mib)

    # 3. Evaluate toy mix vs random bijections
    print(f"\n[1A] toy_mix bijection vs {n_nulls} random bijections (n={n}, k=0; real row gamma=N/2 flagged):")
    hdr_m = (
        f"{'Config':<16} {'Basis':<5} {'TheoFloor':>9} {'NullMean':>9} {'NullMax':>9} "
        f"{'ObsMax':>9} {'Obs/Null':>8} {'log2(O/Th)':>10} {'RealMax':>8} {'Note'}"
    )
    print(hdr_m)
    print("-" * len(hdr_m))
    for variant in ("SetA_Ref", "SetB_Alt"):
        p = make_params(n, variant)
        f_mx = toy_mix(w, n, p)
        for b in bases:
            res = scan_exhaustive_one_basis(f_mx, n, 0, 0, b, tw, plut)
            tb = theo_bound_full_matrix(b, n, 0)
            nm = float(np.mean(null_bij[b]))
            nx = float(np.max(null_bij[b]))
            ratio = res.offleak_keff_max / nm if nm > 0 else float("nan")
            exc = math.log2(res.offleak_keff_max / tb.ceiling) if tb.ceiling > 0 else float("nan")
            print(
                f"{variant + ':mix':<16} {b:<5} {tb.ceiling:>9.5f} {nm:>9.5f} {nx:>9.5f} "
                f"{res.offleak_keff_max:>9.5f} {ratio:>8.3f} {exc:>+10.3f} {res.real_slice_max:>8.5f} {tb.note}"
            )

    # 4. Evaluate toy_decoration_seed across both param sets and 3 (cx, cz) regimes
    print(f"\n[1B] toy_decoration_seed exhaustive scan (n={n}, k={k}, k_eff={k + 1} from ||| 1 oddness):")
    print("     * LeakCtrl = max |T| on leaked k-LSB block (exact 1.0 positive control).")
    print("     * Max(>k)  = max |T| excluding k-LSB block (surfaces the exact (k+1)-th bit ||| 1 leak = 1.0).")
    print("     * ObsMax   = max |T| excluding all k_eff deterministic low bits (true non-trivial ceiling).")
    hdr = (
        f"{'Set':<8} {'(cx,cz)':<7} {'Bas':<3} {'LeakCtrl':>8} {'Max(>k)':>8} "
        f"{'TheoFlr':>8} {'NullMn':>8} {'NullMx':>8} {'ObsMax':>8} "
        f"{'O/Null':>7} {'log2':>7} {'Bias0':>7} {'Diag':>7}"
    )
    print(hdr)
    print("-" * len(hdr))

    top_peaks_report: list[tuple[str, tuple[int, int], BasisScanResult]] = []
    for variant in ("SetA_Ref", "SetB_Alt"):
        p = make_params(n, variant)
        for cx, cz in ((1, 0), (1, 1), (4, 1)):
            d, _, _, _ = toy_decoration_seed(w, cx, cz, n, k, p)
            k_eff = exact_leak_bits(cx, cz, n, k)
            for b in bases:
                res = scan_exhaustive_one_basis(d, n, k, k_eff, b, tw, plut)
                tb = theo_bound_full_matrix(b, n, k_eff)
                nm = float(np.mean(null_k1[b]))
                nx = float(np.max(null_k1[b]))
                ratio = res.offleak_keff_max / nm if nm > 0 else float("nan")
                exc = math.log2(res.offleak_keff_max / tb.ceiling) if tb.ceiling > 0 else float("nan")
                print(
                    f"{variant:<8} {str((cx, cz)):<7} {b:<3} {res.leak_ctrl_max:>8.4f} "
                    f"{res.offleak_k_max:>8.4f} {tb.ceiling:>8.5f} {nm:>8.5f} {nx:>8.5f} "
                    f"{res.offleak_keff_max:>8.5f} {ratio:>7.3f} {exc:>+7.3f} "
                    f"{res.bias_col_max:>7.4f} {res.diag_max:>7.4f}"
                )
                if variant == "SetA_Ref":
                    top_peaks_report.append((variant, (cx, cz), res))

    print(f"\n[1C] Top-5 non-trivial peaks (> k_eff) for SetA_Ref at n={n} (showing v2 and Hamming weight):")
    for variant, pair, res in top_peaks_report:
        peaks_str = ", ".join(
            f"(out={fo:#x}[v2={v2_int(fo, n)},hw={hw_int(fo)}], "
            f"in={fi:#x}[v2={v2_int(fi, n)},hw={hw_int(fi)}], |T|={val:.5f})"
            for val, fo, fi in res.top5_keff[:3]
        )
        print(f"  {variant} {str(pair):<7} {res.basis}: {peaks_str}")
        if len(res.top5_keff) > 3:
            peaks_str2 = ", ".join(
                f"(out={fo:#x}[v2={v2_int(fo, n)},hw={hw_int(fo)}], "
                f"in={fi:#x}[v2={v2_int(fi, n)},hw={hw_int(fi)}], |T|={val:.5f})"
                for val, fo, fi in res.top5_keff[3:5]
            )
            print(f"                    {peaks_str2}")

    elapsed = time.perf_counter() - t0
    print(f"\n[Regime 1 summary] wall={elapsed:.2f}s | est_peak_array_alloc={peak_mib:.2f} MiB")


# ---------------------------------------------------------------------------
# Regime 2: Targeted streaming slices at n=16, 18 (optional n=20; n=8/10 smoke)
# ---------------------------------------------------------------------------

def spectrum_1d_x(
    x_val: np.ndarray, n: int, k_eff: int
) -> tuple[float, float, float, float, tuple[int, float], tuple[int, float]]:
    """
    Computes exact 1D cyclic and Walsh distribution spectra of X(w) using bincount + FFT/FWHT.
    Returns (cyc_ctrl, cyc_max, wal_ctrl, wal_max, cyc_peak, wal_peak).
    """
    n_len = 1 << n
    half = n_len // 2
    hist = np.bincount(x_val.astype(np.int64), minlength=n_len).astype(np.float64)

    # Cyclic 1D spectrum: Phi_C(gamma) = (1/N) * sum_x hist[x] exp(2pi i gamma x / N)
    # Magnitude matches |rfft(hist)| / N on gamma in 0..N/2.
    cyc = np.abs(np.fft.rfft(hist)) * (1.0 / n_len)
    step_keff = 1 << (n - k_eff) if k_eff > 0 else n_len
    gammas = np.arange(half + 1)
    is_leak_c = (gammas % step_keff == 0) if k_eff > 0 else (gammas == 0)
    ctrl_c = float(np.max(cyc[is_leak_c & (gammas > 0)])) if np.any(is_leak_c & (gammas > 0)) else 0.0
    nt_c = ~is_leak_c
    if np.any(nt_c):
        idx_c = int(np.argmax(cyc[nt_c]))
        g_best = int(gammas[nt_c][idx_c])
        c_max = float(cyc[g_best])
    else:
        g_best, c_max = 0, 0.0

    # Walsh 1D spectrum: Phi_W(v) = (1/N) * FWHT(hist)[v]
    wal_vec = hist.copy()
    fwht_inplace(wal_vec)
    wal = np.abs(wal_vec) * (1.0 / n_len)
    lim_keff = (1 << k_eff) if k_eff > 0 else 1
    ctrl_w = float(np.max(wal[1:lim_keff])) if lim_keff > 1 else 0.0
    if lim_keff < n_len:
        v_best = int(np.argmax(wal[lim_keff:])) + lim_keff
        w_max = float(wal[v_best])
    else:
        v_best, w_max = 0, 0.0

    return ctrl_c, c_max, ctrl_w, w_max, (g_best, c_max), (v_best, w_max)


def stream_rows_cc_cw(
    f: np.ndarray, n: int, gammas: list[int], tw: np.ndarray
) -> tuple[float, tuple[int, int, float], float, tuple[int, int, float]]:
    """Streams CC and CW row-by-row for selected output frequencies `gammas`."""
    n_len = 1 << n
    mask = n_len - 1
    f_i64 = f.astype(np.int64, copy=False)
    cc_best = (0, 0, 0.0)
    cw_best = (0, 0, 0.0)
    for g in gammas:
        row = tw[(g * f_i64) & mask]
        cc_mags = np.abs(np.fft.fft(row)) * (1.0 / n_len)
        a_i = int(np.argmax(cc_mags))
        v_cc = float(cc_mags[a_i])
        if v_cc > cc_best[2]:
            cc_best = (g, a_i, v_cc)

        cw_buf = row.copy()
        fwht_inplace(cw_buf)
        cw_mags = np.abs(cw_buf) * (1.0 / n_len)
        u_i = int(np.argmax(cw_mags))
        v_cw = float(cw_mags[u_i])
        if v_cw > cw_best[2]:
            cw_best = (g, u_i, v_cw)
    return cc_best[2], cc_best, cw_best[2], cw_best


def stream_rows_ww_wc(
    f: np.ndarray, n: int, masks_v: list[int], plut: np.ndarray
) -> tuple[float, tuple[int, int, float], float, tuple[int, int, float]]:
    """Streams WW and WC row-by-row for selected Walsh output masks `masks_v`."""
    n_len = 1 << n
    f_i64 = f.astype(np.int64, copy=False)
    ww_best = (0, 0, 0.0)
    wc_best = (0, 0, 0.0)
    for v in masks_v:
        row = plut[v & f_i64].astype(np.float64)
        wc_mags = np.abs(np.fft.rfft(row)) * (1.0 / n_len)
        a_i = int(np.argmax(wc_mags))
        val_wc = float(wc_mags[a_i])
        if val_wc > wc_best[2]:
            wc_best = (v, a_i, val_wc)

        fwht_inplace(row)
        ww_mags = np.abs(row) * (1.0 / n_len)
        u_i = int(np.argmax(ww_mags))
        val_ww = float(ww_mags[u_i])
        if val_ww > ww_best[2]:
            ww_best = (v, u_i, val_ww)
    return ww_best[2], ww_best, wc_best[2], wc_best


def stream_inner_cc(
    lo0: np.ndarray, hi0: np.ndarray, n: int, pairs: list[tuple[int, int]], tw: np.ndarray
) -> tuple[float, tuple[int, int, int, float]]:
    """Single 1D FFT per (eta0, zeta0) pair: E_w[psi_{eta0}(lo0) psi_{zeta0}(hi0) psi_{-delta}(w)]."""
    n_len = 1 << n
    mask = n_len - 1
    lo_i = lo0.astype(np.int64, copy=False)
    hi_i = hi0.astype(np.int64, copy=False)
    best = (0, 0, 0, 0.0)
    for eta, zeta in pairs:
        phase = (eta * lo_i + zeta * hi_i) & mask
        mags = np.abs(np.fft.fft(tw[phase])) * (1.0 / n_len)
        d_i = int(np.argmax(mags))
        val = float(mags[d_i])
        if val > best[3]:
            best = (eta, zeta, d_i, val)
    return best[3], best


def _low_freq_gammas(n: int, k: int, k_eff: int) -> list[int]:
    """Low-frequency cyclic rows gamma = 2^v for v >= n//2 - k (plus small odd multiples)."""
    v_start = max(0, n // 2 - k)
    v_end = max(v_start, n - k_eff)  # exclusive: avoids trivial k_eff leak
    gammas: list[int] = []
    seen = set()
    n_len = 1 << n
    for v in range(v_start, v_end):
        for mult in (1, 3):
            g = (mult << v) & (n_len - 1)
            if g != 0 and g < (n_len // 2) and (g % (1 << (n - k_eff)) != 0) and g not in seen:
                gammas.append(g)
                seen.add(g)
    # Also ensure gamma = 1, 2, 3 (lowest absolute cyclic frequencies) are probed
    for g in (1, 2, 3):
        if g < (n_len // 2) and (g % (1 << (n - k_eff)) != 0) and g not in seen:
            gammas.append(g)
            seen.add(g)
    return sorted(gammas)


def _structured_walsh_masks(n: int, k_eff: int) -> list[int]:
    """High-v2 / low-Hamming-weight Walsh masks v >= 2^{k_eff}."""
    masks: list[int] = []
    # Weight-1 masks above the deterministic k_eff bits
    for b in range(k_eff, n):
        masks.append(1 << b)
    # Weight-2 adjacent masks
    for b in range(k_eff, n - 1):
        masks.append((1 << b) | (1 << (b + 1)))
    # Weight-2 pairing lowest active bit with high bits
    if k_eff < n:
        for b in range(k_eff + 2, n, 2):
            masks.append((1 << k_eff) | (1 << b))
    return masks


def _inner_cc_pairs(n: int, p: ToyParams) -> list[tuple[int, int]]:
    """Cancellation slice eta0 + zeta0 == 0 plus small / outerDecor-pulled-back pairs."""
    n_len = 1 << n
    mask = n_len - 1
    pairs: list[tuple[int, int]] = []
    seen = set()

    def add(e: int, z: int) -> None:
        e &= mask
        z &= mask
        if (e == 0 and z == 0) or (e, z) in seen:
            return
        seen.add((e, z))
        pairs.append((e, z))

    # 1. Exact cancellation slice eta0 + zeta0 == 0 (mod 2^n)
    for v in range(n):
        e = 1 << v
        add(e, (-e) & mask)
    for m in (3, 5, 7):
        add(m, (-m) & mask)

    # 2. Small / single-register / outerDecor pullback pairs
    for e, z in (
        (1, 0),
        (0, 1),
        (1, 1),
        (1, 2),
        (2, 1),
        ((1 << p.rot_res) + 1, 1 << p.rot_res),
        (((1 << p.rot_res) + 1) << 1, 1 << (p.rot_res + 1)),
    ):
        add(e, z)
    return pairs


def run_regime2(
    n_list: list[int],
    k_map: dict[int, list[int]],
    rng: np.random.Generator,
    n_nulls: int = 5,
) -> None:
    print("\n" + "=" * 92)
    print(f"REGIME 2: TARGETED STREAMING SLICES (n={n_list})")
    print("=" * 92)

    for n in n_list:
        t0 = time.perf_counter()
        n_len = 1 << n
        w = np.arange(n_len, dtype=np.uint64)
        tw = make_twiddle_lut(n)
        plut = make_parity_lut(n)
        # Peak memory: tw (16N) + a couple 1D complex128 buffers (16N * 2) + uint64 arrays (8N * 4)
        peak_mib = (n_len * (16 * 3 + 8 * 4 + 1)) / (1024.0 ** 2)

        print(f"\n--- n={n} (N={n_len}) ---")

        # (A) Direct innerCC (xSetSeed) check (independent of k, cx, cz)
        print(f"  [2A] Direct innerCC (xSetSeed) slice vs {n_nulls} random pair nulls (n={n}):")
        p_ref = make_params(n, "SetA_Ref")
        inner_pairs_ref = _inner_cc_pairs(n, p_ref)
        # Theoretical complex bound over inner_pairs_ref
        tb_in = math.sqrt(math.log(max(len(inner_pairs_ref) * n_len, 2)) / n_len)
        null_in_vals: list[float] = []
        for _ in range(n_nulls):
            lo_r = rng.integers(0, n_len, size=n_len, dtype=np.uint64)
            hi_r = rng.integers(0, n_len, size=n_len, dtype=np.uint64)
            v_null, _ = stream_inner_cc(lo_r, hi_r, n, inner_pairs_ref, tw)
            null_in_vals.append(v_null)
        null_in_mean = float(np.mean(null_in_vals))
        null_in_max = float(np.max(null_in_vals))

        for variant in ("SetA_Ref", "SetB_Alt"):
            p = make_params(n, variant)
            pairs = _inner_cc_pairs(n, p)
            lo0, hi0 = toy_xset_seed(w, n, p)
            obs_in, (e_b, z_b, d_b, _) = stream_inner_cc(lo0, hi0, n, pairs, tw)
            # Also report cancellation slice (eta + zeta == 0) specifically
            cancel_pairs = [(e, z) for (e, z) in pairs if ((e + z) & (n_len - 1)) == 0]
            obs_cancel, _ = stream_inner_cc(lo0, hi0, n, cancel_pairs, tw)
            ratio = obs_in / null_in_mean
            exc = math.log2(obs_in / tb_in)
            print(
                f"    {variant:<8}: Theo={tb_in:.5f} | NullMn={null_in_mean:.5f} NullMx={null_in_max:.5f} | "
                f"Obs={obs_in:.5f} (cancel={obs_cancel:.5f}) | O/N={ratio:.3f} log2={exc:+.3f} "
                f"peak=(eta={e_b:#x}, zeta={z_b:#x}, delta={d_b:#x})"
            )

        # (B) 1D spectrum of X and streamed 4-basis slices per k
        for k in k_map[n]:
            k_eff = k + 1  # holds for all 3 regimes (1,0), (1,1), (4,1)
            gammas = _low_freq_gammas(n, k, k_eff)
            wmasks = _structured_walsh_masks(n, k_eff)

            # Build 5 null baselines for X-1D and streamed rows
            null_xc, null_xw = [], []
            null_cc, null_cw, null_ww, null_wc = [], [], [], []
            for _ in range(n_nulls):
                f_null = random_leaked_map(rng, n, k)
                x_null = (f_null ^ w) & np.uint64(n_len - 1)
                # Force x_null to have k_eff constant low bits for exact 1D X comparison
                x_null = (x_null >> np.uint64(k_eff)) << np.uint64(k_eff)
                _, xc_m, _, xw_m, _, _ = spectrum_1d_x(x_null, n, k_eff)
                null_xc.append(xc_m)
                null_xw.append(xw_m)
                c_m, _, cw_m, _ = stream_rows_cc_cw(f_null, n, gammas, tw)
                ww_m, _, wc_m, _ = stream_rows_ww_wc(f_null, n, wmasks, plut)
                null_cc.append(c_m)
                null_cw.append(cw_m)
                null_ww.append(ww_m)
                null_wc.append(wc_m)

            # Theoretical bounds
            n_xc_distinct = (n_len // 2) - (1 << (k_eff - 1))
            tb_xc = math.sqrt(math.log(max(n_xc_distinct, 2)) / n_len)
            tb_xw = math.sqrt(2.0 * math.log(max(n_len - (1 << k_eff), 2)) / n_len)
            tb_cc = theo_bound_subset("CC", n, gammas).ceiling
            tb_cw = theo_bound_subset("CW", n, gammas).ceiling
            tb_ww = theo_bound_subset("WW", n, wmasks).ceiling
            tb_wc = theo_bound_subset("WC", n, wmasks).ceiling

            print(
                f"\n  [2B] n={n}, k={k} (k_eff={k_eff}) | 1D X spectrum & streamed rows "
                f"({len(gammas)} low-freq CC/CW rows, {len(wmasks)} Walsh WW/WC rows):"
            )
            hdr2 = (
                f"    {'Set':<8} {'(cx,cz)':<7} {'Slice':<7} {'TheoFlr':>8} {'NullMn':>8} "
                f"{'NullMx':>8} {'ObsMax':>8} {'O/Null':>7} {'log2':>7} {'Peak'}"
            )
            print(hdr2)
            print("    " + "-" * (len(hdr2) - 4))

            for variant in ("SetA_Ref", "SetB_Alt"):
                p = make_params(n, variant)
                for cx, cz in ((1, 0), (1, 1), (4, 1)):
                    d, x_val, _, _ = toy_decoration_seed(w, cx, cz, n, k, p)
                    ke = exact_leak_bits(cx, cz, n, k)
                    _, xc_m, _, xw_m, (gc, _), (vw, _) = spectrum_1d_x(x_val, n, ke)
                    cc_m, cc_pk, cw_m, cw_pk = stream_rows_cc_cw(d, n, gammas, tw)
                    ww_m, ww_pk, wc_m, wc_pk = stream_rows_ww_wc(d, n, wmasks, plut)

                    rows_out = [
                        ("X-1D-C", tb_xc, null_xc, xc_m, f"g={gc:#x}[v2={v2_int(gc, n)}]"),
                        ("X-1D-W", tb_xw, null_xw, xw_m, f"v={vw:#x}[hw={hw_int(vw)}]"),
                        ("CC-low", tb_cc, null_cc, cc_m, f"g={cc_pk[0]:#x},a={cc_pk[1]:#x}"),
                        ("CW-low", tb_cw, null_cw, cw_m, f"g={cw_pk[0]:#x},u={cw_pk[1]:#x}"),
                        ("WW-str", tb_ww, null_ww, ww_m, f"v={ww_pk[0]:#x},u={ww_pk[1]:#x}"),
                        ("WC-str", tb_wc, null_wc, wc_m, f"v={wc_pk[0]:#x},a={wc_pk[1]:#x}"),
                    ]
                    for label, tb_v, n_arr, obs_v, pk_s in rows_out:
                        nm = float(np.mean(n_arr))
                        nx = float(np.max(n_arr))
                        rat = obs_v / nm if nm > 0 else float("nan")
                        exc = math.log2(obs_v / tb_v) if (tb_v > 0 and obs_v > 0) else float("nan")
                        print(
                            f"    {variant:<8} {str((cx, cz)):<7} {label:<7} {tb_v:>8.5f} "
                            f"{nm:>8.5f} {nx:>8.5f} {obs_v:>8.5f} {rat:>7.3f} {exc:>+7.3f} {pk_s}"
                        )

        elapsed = time.perf_counter() - t0
        print(f"  [n={n} summary] wall={elapsed:.2f}s | est_peak_array_alloc={peak_mib:.2f} MiB")


# ---------------------------------------------------------------------------
# Separate outerDecor transparency check (exact at n=6; Monte Carlo at n>=12)
# ---------------------------------------------------------------------------

def run_outer_decor_transparency(n_sample_list: list[int], rng: np.random.Generator) -> None:
    print("\n" + "=" * 92)
    print("OUTER-DECOR TRANSPARENCY CHECK (exact 2D FFT at n=6; sampled (lo, hi) at larger n)")
    print("=" * 92)
    t0 = time.perf_counter()

    # 1. Exact 2D FFT at n=6 (N=64 -> 64x64 = 4096 total states, < 1 MiB)
    n6 = 6
    k6 = 1
    n6_len = 1 << n6
    mask6 = n6_len - 1
    grid = np.arange(n6_len, dtype=np.uint64)
    lo_g, hi_g = np.meshgrid(grid, grid, indexing="ij")
    lo_flat = lo_g.ravel()
    hi_flat = hi_g.ravel()
    tw6 = make_twiddle_lut(n6)
    # Null floor for a 64 x 64 = 4096-entry 2D FFT of a random map (N_states = 4096)
    null_2d_floor = math.sqrt(math.log(n6_len * n6_len) / (n6_len * n6_len))
    alpha1 = 1 << (n6 // 2 - k6)  # 2^(3 - 1) = 4 -> 2^k * alpha1 = 2^3 = 8 (kills hi32 & signExtend)

    print(f"  [Exact n=6, k={k6}, alpha1={alpha1:#x} (v2={v2_int(alpha1, n6)}); random-map 2D floor={null_2d_floor:.5f}]")
    for variant in ("SetA_Ref", "SetB_Alt"):
        p = make_params(n6, variant)
        for cx, cz in ((1, 0), (1, 1), (4, 1)):
            x_out = toy_outer_decor(lo_flat, hi_flat, cx, cz, n6, k6, p)
            phase_2d = tw6[(alpha1 * x_out.astype(np.int64)) & mask6].reshape(n6_len, n6_len)
            spec_2d = np.abs(np.fft.fft2(phase_2d)) / (n6_len * n6_len)
            flat_idx = int(np.argmax(spec_2d))
            e_b, z_b = divmod(flat_idx, n6_len)
            peak_val = float(spec_2d[e_b, z_b])
            print(
                f"    {variant:<8} {str((cx, cz)):<7}: max|outerCC|={peak_val:.5f} "
                f"({peak_val / null_2d_floor:6.2f}x floor) at (eta0={e_b:#x}, zeta0={z_b:#x})"
            )

    # 2. Sampled (lo0, hi0) transparency at larger n (zero N^2 memory)
    m_samp = 65536
    mc_noise = 1.0 / math.sqrt(m_samp)
    print(f"\n  [Sampled outerDecor check: M={m_samp} random (lo0, hi0) pairs; MC 1-sigma noise={mc_noise:.5f}]")
    print("   Tests (a) 1-step pullback to (lo1, hi1) after call 1, and (b) 2-step pullback to (lo0, hi0):")
    for n in n_sample_list:
        k = 2
        n_len = 1 << n
        mask = n_len - 1
        half = n // 2
        alpha_low = 1 << (half - k)  # 2^k * alpha_low = 2^(n/2) -> kills hi_h & signExtend
        lo0 = rng.integers(0, n_len, size=m_samp, dtype=np.uint64)
        hi0 = rng.integers(0, n_len, size=m_samp, dtype=np.uint64)
        for variant in ("SetA_Ref", "SetB_Alt"):
            p = make_params(n, variant)
            # Step 1 produces (lo1, hi1)
            _, lo1, hi1 = toy_next_n(lo0, hi0, n, p)
            # Analytical pullback to (lo1, hi1) for cx=1, cz=0:
            # z1 = rotl(lo1 + hi1, rot_res) + lo1 => eta1 = 2^rot_res + 1, zeta1 = 2^rot_res
            eta1 = ((1 << p.rot_res) + 1) & mask
            zeta1 = (1 << p.rot_res) & mask
            # Analytical diagonal pullback to (lo0, hi0) through next64 update:
            # rotl(x, r) under multiplier 2^a has dominant frequency 2^{(a + r) mod n}
            c_lo0 = (
                (1 << ((p.rot_res + p.rot_lo) % n))
                + (1 << p.rot_lo)
                + eta1 * (1 + (1 << p.shl_h))
                + (1 << ((p.rot_res + p.rot_hi) % n))
            ) & mask
            c_hi0 = (
                eta1 * (1 + (1 << p.shl_h))
                + (1 << ((p.rot_res + p.rot_hi) % n))
            ) & mask

            for cx, cz in ((1, 0), (1, 1)):
                x_out = toy_outer_decor(lo0, hi0, cx, cz, n, k, p)
                ph_out = ((alpha_low * x_out.astype(np.int64)) & mask) * (2.0 * math.pi / n_len)
                ph_s1 = ((eta1 * lo1.astype(np.int64) + zeta1 * hi1.astype(np.int64)) & mask) * (2.0 * math.pi / n_len)
                ph_s0 = ((c_lo0 * lo0.astype(np.int64) + c_hi0 * hi0.astype(np.int64)) & mask) * (2.0 * math.pi / n_len)
                corr_s1 = float(np.abs(np.mean(np.exp(1j * (ph_out - ph_s1)))))
                corr_s0 = float(np.abs(np.mean(np.exp(1j * (ph_out - ph_s0)))))
                print(
                    f"    n={n:>2} {variant:<8} {str((cx, cz)):<7} alpha={alpha_low:#x}: "
                    f"|corr(lo1,hi1)|={corr_s1:.5f} ({corr_s1 / mc_noise:6.1f}sig) | "
                    f"|corr(lo0,hi0)|={corr_s0:.5f} ({corr_s0 / mc_noise:5.1f}sig)"
                )

    peak_mib = (m_samp * 16 * 4) / (1024.0 ** 2)
    print(f"  [outerDecor summary] wall={time.perf_counter() - t0:.2f}s | est_peak_array_alloc={peak_mib:.2f} MiB")


# ---------------------------------------------------------------------------
# Bonus: Exact 64-bit Lagrange/Gauss 2D lattice reduction on kMix1 and kMix2
# ---------------------------------------------------------------------------

def _naf_weight(x: int) -> int:
    x = abs(x)
    w = 0
    while x > 0:
        if x & 1:
            z = 2 - (x & 3)
            x -= z
            w += 1
        x >>= 1
    return w


def _centered_mod(x: int, mod: int) -> int:
    r = x % mod
    return r - mod if r >= (mod >> 1) else r


def gauss_2d_reduce(
    v1: tuple[int, int], v2: tuple[int, int]
) -> tuple[tuple[int, int], tuple[int, int]]:
    def norm2(v: tuple[int, int]) -> int:
        return v[0] * v[0] + v[1] * v[1]

    def dot(a: tuple[int, int], b: tuple[int, int]) -> int:
        return a[0] * b[0] + a[1] * b[1]

    while True:
        if norm2(v2) < norm2(v1):
            v1, v2 = v2, v1
        n1 = norm2(v1)
        if n1 == 0:
            break
        d = dot(v1, v2)
        mu = (2 * d + n1) // (2 * n1) if d >= 0 else -((2 * (-d) + n1) // (2 * n1))
        if mu == 0:
            break
        cand = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])
        if norm2(cand) >= norm2(v2):
            break
        v2 = cand
    return v1, v2


def run_lattice_64_check() -> None:
    print("\n" + "=" * 92)
    print("BONUS: EXACT 64-BIT LAGRANGE/GAUSS 2D LATTICE CHECK ON kMix1 & kMix2 (mod 2^64)")
    print("=" * 92)
    t0 = time.perf_counter()
    mod = 1 << 64
    minkowski_ref = math.sqrt(2.0 / math.sqrt(3.0)) * (2.0 ** 32)
    print(f"  Random 2D lattice det=2^64 Minkowski benchmark: ||v||_2 ~ {minkowski_ref:.3e} (~2^{math.log2(minkowski_ref):.2f})")

    targets = [
        ("kMix1", REF_KMIX1_64),
        ("kMix2", REF_KMIX2_64),
        ("kMix1*kMix2", (REF_KMIX1_64 * REF_KMIX2_64) % mod),
    ]
    for name, c in targets:
        # Unweighted 2D lattice L = {(alpha, beta) : beta == alpha * c (mod 2^64)}
        v1, v2 = gauss_2d_reduce((1, c), (0, mod))
        best_l2 = (math.hypot(v1[0], v1[1]), v1[0], v1[1])
        best_naf = (10**9, 0, 0)
        best_hw = (10**9, 0, 0)

        # Scan weighted lattices (2^s * alpha, beta) + small integer combos of reduced basis
        for s in (-16, -8, 0, 8, 16):
            if s >= 0:
                scale_a, scale_b = 1 << s, 1
            else:
                scale_a, scale_b = 1, 1 << (-s)
            b1, b2 = gauss_2d_reduce((scale_a, scale_b * c), (0, scale_b * mod))
            for i in range(-8, 9):
                for j in range(-8, 9):
                    if i == 0 and j == 0:
                        continue
                    a_raw = (i * b1[0] + j * b2[0]) // scale_a
                    b_raw = (i * b1[1] + j * b2[1]) // scale_b
                    a_c = _centered_mod(a_raw, mod)
                    b_c = _centered_mod(b_raw, mod)
                    if a_c == 0:
                        continue
                    assert (a_c * c - b_c) % mod == 0
                    l2 = math.hypot(a_c, b_c)
                    if l2 < best_l2[0]:
                        best_l2 = (l2, a_c, b_c)
                    naf_tot = _naf_weight(a_c) + _naf_weight(b_c)
                    if naf_tot < best_naf[0]:
                        best_naf = (naf_tot, a_c, b_c)
                    hw_tot = hw_int(a_c % mod) + hw_int(b_c % mod)
                    if hw_tot < best_hw[0]:
                        best_hw = (hw_tot, a_c, b_c)

        l2_v, a_l2, b_l2 = best_l2
        naf_v, a_naf, b_naf = best_naf
        hw_v, a_hw, b_hw = best_hw
        print(f"\n  {name} = {c:#018x}:")
        print(
            f"    Shortest L2  : ||(a,b)||_2 = 2^{math.log2(l2_v):.2f} "
            f"(|a|=2^{math.log2(abs(a_l2)):.2f}, |b|=2^{math.log2(abs(b_l2)):.2f}) | "
            f"a={a_l2}, b={b_l2}"
        )
        print(
            f"    Min NAF sum  : naf(a)+naf(b) = {naf_v} "
            f"(naf(a)={_naf_weight(a_naf)}, naf(b)={_naf_weight(b_naf)}) | "
            f"a={a_naf}, b={b_naf}"
        )
        print(
            f"    Min HW sum   : hw(a mod 2^64)+hw(b mod 2^64) = {hw_v} "
            f"(hw(a)={hw_int(a_hw % mod)}, hw(b)={hw_int(b_hw % mod)})"
        )

    print(f"\n  [Lattice summary] wall={time.perf_counter() - t0:.3f}s | est_peak_array_alloc=0.01 MiB")


# ---------------------------------------------------------------------------
# Entrypoint
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Empirical CC/WW/CW/WC Fourier transfer benchmark for scaled toy decorationSeed."
    )
    parser.add_argument("--smoke", action="store_true", help="Fast smoke run at n=8 (Regime 1) and n=8,10 (Regime 2).")
    parser.add_argument("--include-n20", action="store_true", help="Include n=20 in Regime 2 streaming.")
    parser.add_argument("--include-n22", action="store_true", help="Include n=22 in Regime 2 streaming (~320 MiB peak).")
    parser.add_argument("--seed", type=int, default=20261217, help="Deterministic NumPy RNG seed.")
    parser.add_argument("--nulls", type=int, default=5, help="Number of empirical random null maps per baseline.")
    args = parser.parse_args()

    t_all = time.perf_counter()
    rng = np.random.default_rng(args.seed)

    if args.smoke:
        n_r1, k_r1 = 8, 2
        n_r2 = [8, 10]
        k_r2 = {8: [2], 10: [2, 4]}
        n_outer = [8, 10]
        param_ns = [6, 8, 10]
    else:
        n_r1, k_r1 = 12, 2
        n_r2 = [16, 18]
        if args.include_n20:
            n_r2.append(20)
        if args.include_n22:
            n_r2.append(22)
        k_r2 = {n: [2, 4] for n in n_r2}
        n_outer = [12, 16] + ([22] if args.include_n22 else [])
        param_ns = [6, 12] + n_r2

    print(f"fourier_toy_bench.py | seed={args.seed} | mode={'SMOKE' if args.smoke else 'FULL'} | nulls={args.nulls}")
    print_param_table(param_ns)
    run_sanity_checks(n_r1, k_r1)
    run_regime1(n_r1, k_r1, rng, n_nulls=args.nulls)
    run_regime2(n_r2, k_r2, rng, n_nulls=args.nulls)
    run_outer_decor_transparency(n_outer, rng)
    run_lattice_64_check()

    print("\n" + "=" * 92)
    print(f"TOTAL WALL-CLOCK TIME: {time.perf_counter() - t_all:.2f}s")
    print("=" * 92)


if __name__ == "__main__":
    main()
