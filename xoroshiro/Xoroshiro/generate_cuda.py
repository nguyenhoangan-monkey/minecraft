#!/usr/bin/env python3
"""Generate CUDA bit-level solver assignments from a GF(2) state transition system."""

import argparse
from pathlib import Path
import random
from typing import Optional

import numpy as np

# ---------------------------------------------------------------------------
# Default configuration
# ---------------------------------------------------------------------------

DEFAULT_MATRIX_PATH = "state_matrix_regular.npz"
DEFAULT_SOLUTION_HEX = (
    "0008000000080000"  # S1_lo
    "0000801200000002"  # S1_hi
    "0004018300008000"  # S2_lo
    "14002a0000051001"  # S2_hi
    "0000400020005000"  # S1_ca
    "8006800880004001"  # S1_is
    "0000000000000000"  # S1_cb
    "ffffffffffffffff"  # S1_out
    "0000000100004000"  # S2_ca
    "0001000000040000"  # S2_is
    "0002000080004000"  # S2_cb
    "ffffffffffffffff"  # S2_out
)

ROW_ORDER = [
    "S1_lo", "S1_hi", "S2_lo", "S2_hi",
    "S1_ca", "S1_is", "S1_cb", "S1_out",
    "S2_ca", "S2_is", "S2_cb", "S2_out",
]
COL_ORDER = ["S1_lo", "S1_hi", "S1_ca", "S1_cb", "S2_ca", "S2_cb"]
STATES = ("S1", "S2")


# ---------------------------------------------------------------------------
# System construction
# ---------------------------------------------------------------------------

def build_variable_lists() -> tuple[list[str], list[str]]:
    row_vars = [f"{prefix}_{bit:02d}" for prefix in ROW_ORDER for bit in range(63, -1, -1)]
    col_vars = [f"{prefix}_{bit:02d}" for prefix in COL_ORDER for bit in range(63, -1, -1)]
    return row_vars, col_vars


def build_addition_relations() -> tuple[list[tuple[str, ...]], list[tuple[str, tuple[str, ...]]]]:
    """Return per-state linear XOR relations and all nonlinear carry operations."""
    syms_lo = [f"lo_{i:02d}" for i in range(64)]
    syms_hi = [f"hi_{i:02d}" for i in range(64)]
    syms_ca = [f"ca_{i:02d}" for i in range(64)]
    syms_is = [f"is_{i:02d}" for i in range(64)]
    syms_cb = [f"cb_{i:02d}" for i in range(64)]
    syms_out = [f"out_{i:02d}" for i in range(64)]
    syms_is_rot = syms_is[47:] + syms_is[:47]

    first_lin, first_nonlin = [], []
    second_lin, second_nonlin = [], []

    for i in range(64):
        if i == 0:
            first_lin.append((syms_is[i], syms_lo[i], syms_hi[i]))
            first_nonlin.append((syms_ca[i], (syms_lo[i], syms_hi[i])))
            second_lin.append((syms_out[i], syms_is_rot[i], syms_lo[i]))
            second_nonlin.append((syms_cb[i], (syms_is_rot[i], syms_lo[i])))
        else:
            first_lin.append((syms_is[i], syms_ca[i - 1], syms_lo[i], syms_hi[i]))
            first_nonlin.append((syms_ca[i], (syms_ca[i - 1], syms_lo[i], syms_hi[i])))
            second_lin.append((syms_out[i], syms_cb[i - 1], syms_is_rot[i], syms_lo[i]))
            second_nonlin.append((syms_cb[i], (syms_cb[i - 1], syms_is_rot[i], syms_lo[i])))

    linear_relations = first_lin + second_lin
    carry_ops = [
        (f"{state}_{out}", tuple(f"{state}_{inp}" for inp in inputs))
        for state in STATES
        for out, inputs in (first_nonlin + second_nonlin)
    ]
    return linear_relations, carry_ops


def build_linear_system(
    matrix_path: str | Path,
    row_vars: list[str],
    col_vars: list[str],
    linear_relations: list[tuple[str, ...]],
) -> np.ndarray:
    with np.load(matrix_path) as data:
        state_transition_matrix = data["state_matrix"]

    first_state = np.eye(128, dtype=np.uint8)
    second_state = (state_transition_matrix @ first_state.T).T % 2
    both_states = np.vstack([first_state, second_state]).astype(bool)

    full_system = np.zeros((len(row_vars), len(col_vars)), dtype=bool)
    full_system[: both_states.shape[0], : both_states.shape[1]] = both_states

    col_index = {name: idx for idx, name in enumerate(col_vars)}
    row_index = {name: idx for idx, name in enumerate(row_vars)}

    for r_idx, name in enumerate(row_vars):
        if name in col_index:
            full_system[r_idx, col_index[name]] = True

    for state in STATES:
        for rel in linear_relations:
            y_idx = row_index[f"{state}_{rel[0]}"]
            if full_system[y_idx].any():
                raise ValueError(f"Target row '{state}_{rel[0]}' is already populated.")
            for x_sym in rel[1:]:
                x_idx = row_index[f"{state}_{x_sym}"]
                if not full_system[x_idx].any():
                    raise ValueError(f"Source row '{state}_{x_sym}' is empty for relation {rel}.")
                full_system[y_idx] ^= full_system[x_idx]

    return full_system


def hex_to_bool_array(hex_string: str) -> np.ndarray:
    clean = hex_string.strip()
    if clean.startswith(("0x", "0X")):
        clean = clean[2:]
    try:
        raw_bytes = bytes.fromhex(clean)
    except ValueError as exc:
        raise ValueError(f"Invalid hex string: {hex_string}") from exc
    return np.unpackbits(np.frombuffer(raw_bytes, dtype=np.uint8)).astype(bool)


# ---------------------------------------------------------------------------
# GF(2) dependency & minimum-weight coset solver
# ---------------------------------------------------------------------------

def _bool_to_int(arr: np.ndarray) -> int:
    out = 0
    for i in np.flatnonzero(arr):
        out |= 1 << int(i)
    return out


def _int_to_bool(n: int, length: int) -> np.ndarray:
    return np.fromiter(((n >> i) & 1 for i in range(length)), count=length, dtype=bool)


def _greedy_descent(seed: int, seed_w: int, basis_ints: list[int]) -> tuple[int, int]:
    current, best_w = seed, seed_w
    improved = True
    while improved:
        improved = False
        for vec in basis_ints:
            cand = current ^ vec
            w = cand.bit_count()
            if w < best_w:
                current, best_w = cand, w
                improved = True
    return current, best_w


def _min_weight_rep(
    c0_int: int,
    basis_ints: list[int],
    exhaustive_limit: int = 24,
    pair_limit: int = 50,
    n_restarts: int = 3,
    restart_flips: int = 2,
) -> int:
    null_dim = len(basis_ints)
    if null_dim <= exhaustive_limit:
        best = c0_int
        best_w = best.bit_count()
        combo = 0
        prev_gray = 0
        for g in range(1, 1 << null_dim):
            gray = g ^ (g >> 1)
            flip = gray ^ prev_gray
            bit = (flip & -flip).bit_length() - 1
            combo ^= basis_ints[bit]
            prev_gray = gray
            cand = c0_int ^ combo
            w = cand.bit_count()
            if w < best_w:
                best, best_w = cand, w
                if best_w == 0:
                    break
        return best

    best, best_w = _greedy_descent(c0_int, c0_int.bit_count(), basis_ints)

    if null_dim > 1:
        light = sorted(basis_ints, key=lambda x: x.bit_count())[:pair_limit]
        improved = True
        while improved:
            improved = False
            for i in range(len(light)):
                for j in range(i + 1, len(light)):
                    cand = best ^ light[i] ^ light[j]
                    w = cand.bit_count()
                    if w < best_w:
                        best, best_w = cand, w
                        improved = True

    for _ in range(n_restarts):
        seed = c0_int
        for vec in random.sample(basis_ints, min(restart_flips, null_dim)):
            seed ^= vec
        cand, w_cand = _greedy_descent(seed, seed.bit_count(), basis_ints)
        if w_cand < best_w:
            best, best_w = cand, w_cand

    return best


def dependency_info(matrix: np.ndarray, selected: np.ndarray) -> tuple[np.ndarray, np.ndarray, int]:
    """Find unselected rows linearly dependent on selected rows, with minimal XOR weight."""
    m = np.asarray(matrix, dtype=bool)
    sel = np.asarray(selected, dtype=bool)

    num_rows, num_cols = m.shape
    selected_rows = np.flatnonzero(sel)
    unselected_rows = np.flatnonzero(~sel)

    k = selected_rows.size
    dep = np.zeros(num_rows, dtype=bool)
    dep_matrix = np.zeros((num_rows, num_rows), dtype=bool)
    if k == 0:
        return dep, dep_matrix, 0

    dep_matrix[selected_rows, selected_rows] = True

    work = m[selected_rows].copy()
    comb = np.eye(k, dtype=bool)

    piv_rows, piv_cols = [], []
    row = 0
    for col in range(num_cols):
        cand = np.flatnonzero(work[row:, col]) + row
        if cand.size == 0:
            continue
        piv = cand[0]
        if piv != row:
            work[[row, piv]] = work[[piv, row]]
            comb[[row, piv]] = comb[[piv, row]]

        piv_rows.append(row)
        piv_cols.append(col)

        mask = (np.arange(k) != row) & work[:, col]
        work[mask] ^= work[row]
        comb[mask] ^= comb[row]
        row += 1
        if row == k:
            break

    rank_sel = row
    a_piv = work[piv_rows] if rank_sel else np.empty((0, num_cols), dtype=bool)
    comb_piv = comb[piv_rows] if rank_sel else np.empty((0, k), dtype=bool)
    basis_ints = [_bool_to_int(r) for r in comb[rank_sel:]]

    for idx in unselected_rows:
        v = m[idx].copy()
        c = np.zeros(k, dtype=bool)
        for piv_vec, piv_col, coeff_vec in zip(a_piv, piv_cols, comb_piv):
            if v[piv_col]:
                v ^= piv_vec
                c ^= coeff_vec

        if v.any():
            continue

        best_int = _min_weight_rep(_bool_to_int(c), basis_ints)
        dep[idx] = True
        dep_matrix[idx, selected_rows] = _int_to_bool(best_int, k)

    return dep, dep_matrix, rank_sel


def min_weight_dependent_row(dep_matrix: np.ndarray, dep: np.ndarray) -> Optional[int]:
    valid_indices = np.flatnonzero(dep)
    if valid_indices.size == 0:
        return None
    row_sums = dep_matrix[valid_indices].sum(axis=1)
    return int(valid_indices[np.argmin(row_sums)])


# ---------------------------------------------------------------------------
# CUDA code generation
# ---------------------------------------------------------------------------

def format_var(name: str) -> str:
    prefix, suffix = name.rsplit("_", 1)
    if not suffix.isdigit():
        raise ValueError(f"Variable name must end with a numeric index: {name!r}")
    return f"{prefix}[{int(suffix)}]"


def format_xor_cuda(output_name: str, input_names: list[str]) -> str:
    rhs = " ^ ".join(format_var(name) for name in input_names)
    return f"{format_var(output_name)} = {rhs};"


def format_carry_cuda(output_name: str, input_names: tuple[str, ...]) -> str:
    args = [format_var(name) for name in input_names]
    if len(args) == 2:
        a, b = args
        rhs = f"{a} & {b}"
    elif len(args) == 3:
        a, b, c = args
        rhs = f"(({a} & {b}) | ({b} & {c}) | ({a} & {c}))"
    else:
        raise ValueError(f"Carry expects 2 or 3 inputs, got {len(args)}")
    return f"{format_var(output_name)} = {rhs};"


def generate_cuda_lines(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
) -> list[str]:
    lines: list[str] = []
    row_index = {name: idx for idx, name in enumerate(row_vars)}

    # Bruteforce guess-bit assignments (exclude known output variables)
    guess_idx = 0
    for is_known, sym in zip(initial_known, row_vars):
        if is_known and "out" not in sym:
            lines.append(f"{format_var(sym)} = guess_bits[{guess_idx}];")
            guess_idx += 1

    indexed_carries = [
        (row_index[out], tuple(row_index[inp] for inp in inputs), out, inputs)
        for out, inputs in carry_ops
    ]
    known = initial_known.copy()

    while True:
        # Exhaust all linearly derivable bits (lowest XOR weight first)
        while True:
            dep, dep_matrix, _ = dependency_info(full_system, known)
            row_idx = min_weight_dependent_row(dep_matrix, dep)
            if row_idx is None:
                break

            input_names = [row_vars[i] for i in np.flatnonzero(dep_matrix[row_idx])]
            lines.append(format_xor_cuda(row_vars[row_idx], input_names))
            known[row_idx] = True

        # Apply the first available nonlinear carry bit
        applied_carry = False
        for out_idx, in_indices, out_name, in_names in indexed_carries:
            if not known[out_idx] and all(known[i] for i in in_indices):
                lines.append(format_carry_cuda(out_name, in_names))
                known[out_idx] = True
                applied_carry = True
                break

        if not applied_carry:
            break

    return lines


# ---------------------------------------------------------------------------
# CLI entry point
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Generate CUDA solver statements.")
    parser.add_argument(
        "--matrix",
        default=DEFAULT_MATRIX_PATH,
        help=f"Path to .npz file containing 'state_matrix' (default: {DEFAULT_MATRIX_PATH})",
    )
    parser.add_argument(
        "--solution",
        default=DEFAULT_SOLUTION_HEX,
        help="Hex bitmask of initially known variables.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional file path to write the generated CUDA code (defaults to stdout).",
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=None,
        help="Optional RNG seed for reproducible heuristic restarts in min-weight search.",
    )
    args = parser.parse_args()

    if args.seed is not None:
        random.seed(args.seed)

    row_vars, col_vars = build_variable_lists()
    linear_relations, carry_ops = build_addition_relations()
    full_system = build_linear_system(args.matrix, row_vars, col_vars, linear_relations)
    initial_known = hex_to_bool_array(args.solution)

    cuda_code = "\n".join(generate_cuda_lines(full_system, row_vars, carry_ops, initial_known))

    if args.output is not None:
        args.output.write_text(cuda_code + "\n", encoding="utf-8")
    else:
        print(cuda_code)


if __name__ == "__main__":
    main()