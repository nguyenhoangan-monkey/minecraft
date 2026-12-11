#!/usr/bin/env python3
import argparse
import random
from pathlib import Path
import numpy as np

DEFAULT_HEADER_IMPORT = "Minecraft.Xoroshiro.Common"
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

ROW_ORDER = (
    "S1_lo", "S1_hi", "S2_lo", "S2_hi",
    "S1_ca", "S1_is", "S1_cb", "S1_out",
    "S2_ca", "S2_is", "S2_cb", "S2_out",
)
COL_ORDER = ("S1_lo", "S1_hi", "S1_ca", "S1_cb", "S2_ca", "S2_cb")
STATES = ("S1", "S2")

LEAN_STEM = {
    "S1_lo": "l", "S1_hi": "h", "S1_ca": "a", "S1_is": "s", "S1_cb": "b", "S1_out": "ω",
    "S2_lo": "L", "S2_hi": "H", "S2_ca": "A", "S2_is": "S", "S2_cb": "B", "S2_out": "Ω",
}
STATE_REGS = ("l", "h", "a", "s", "b", "L", "H", "A", "S", "B")


def split_var(name: str) -> tuple[str, int]:
    prefix, suffix = name.rsplit("_", 1)
    if not suffix.isdigit():
        raise ValueError(f"Variable name must end with a numeric index: {name!r}")
    return prefix, int(suffix)


def hex_to_bool_array(hex_string: str) -> np.ndarray:
    clean = hex_string.strip().removeprefix("0x").removeprefix("0X")
    try:
        raw_bytes = bytes.fromhex(clean)
    except ValueError as exc:
        raise ValueError(f"Invalid hex string: {hex_string}") from exc
    return np.unpackbits(np.frombuffer(raw_bytes, dtype=np.uint8)).astype(bool)


def build_system(
    w: int = 64,
    a: int = 49,
    b: int = 21,
    c: int = 28,
    d: int = 17,
    matrix_path: str | Path | None = None,
) -> tuple[np.ndarray, list[str], list[tuple[str, tuple[str, ...]]]]:
    row_vars = [f"{p}_{i:02d}" for p in ROW_ORDER for i in range(w - 1, -1, -1)]
    col_vars = [f"{p}_{i:02d}" for p in COL_ORDER for i in range(w - 1, -1, -1)]
    row_index = {name: idx for idx, name in enumerate(row_vars)}
    col_index = {name: idx for idx, name in enumerate(col_vars)}

    lo, hi, ca, is_, cb, out = (
        [f"{s}_{i:02d}" for i in range(w)]
        for s in ("lo", "hi", "ca", "is", "cb", "out")
    )
    is_rot = is_[w - d :] + is_[: w - d]

    first_lin, first_nonlin, second_lin, second_nonlin = [], [], [], []
    for i in range(w):
        c1 = (ca[i - 1],) if i else ()
        c2 = (cb[i - 1],) if i else ()
        first_lin.append((is_[i], *c1, lo[i], hi[i]))
        first_nonlin.append((ca[i], (*c1, lo[i], hi[i])))
        second_lin.append((out[i], *c2, is_rot[i], lo[i]))
        second_nonlin.append((cb[i], (*c2, is_rot[i], lo[i])))

    linear_relations = first_lin + second_lin
    carry_ops = [
        (f"{st}_{y}", tuple(f"{st}_{x}" for x in xs))
        for st in STATES
        for y, xs in first_nonlin + second_nonlin
    ]

    full_system = np.zeros((len(row_vars), len(col_vars)), dtype=bool)
    for r_idx, name in enumerate(row_vars):
        if name in col_index:
            full_system[r_idx, col_index[name]] = True

    if matrix_path is not None:
        with np.load(matrix_path) as data:
            state_mat = data["state_matrix"]
        full_system[2 * w : 4 * w, : 2 * w] = (state_mat.T % 2).astype(bool)
    else:
        for i in range(w):
            r_lo = row_index[f"S2_lo_{i:02d}"]
            full_system[r_lo] ^= full_system[row_index[f"S1_lo_{(i - a) % w:02d}"]]
            full_system[r_lo] ^= full_system[row_index[f"S1_lo_{i:02d}"]]
            full_system[r_lo] ^= full_system[row_index[f"S1_hi_{i:02d}"]]
            if i >= b:
                full_system[r_lo] ^= full_system[row_index[f"S1_lo_{i - b:02d}"]]
                full_system[r_lo] ^= full_system[row_index[f"S1_hi_{i - b:02d}"]]

            r_hi = row_index[f"S2_hi_{i:02d}"]
            full_system[r_hi] ^= full_system[row_index[f"S1_lo_{(i - c) % w:02d}"]]
            full_system[r_hi] ^= full_system[row_index[f"S1_hi_{(i - c) % w:02d}"]]

    for state in STATES:
        for rel in linear_relations:
            y_idx = row_index[f"{state}_{rel[0]}"]
            for x_sym in rel[1:]:
                full_system[y_idx] ^= full_system[row_index[f"{state}_{x_sym}"]]

    return full_system, row_vars, carry_ops


def _bool_to_int(arr: np.ndarray) -> int:
    return sum(1 << int(i) for i in np.flatnonzero(arr))


def _int_to_bool(n: int, length: int) -> np.ndarray:
    return np.fromiter(((n >> i) & 1 for i in range(length)), count=length, dtype=bool)


def _greedy_descent(seed: int, basis_ints: list[int]) -> tuple[int, int]:
    current, best_w, improved = seed, seed.bit_count(), True
    while improved:
        improved = False
        for vec in basis_ints:
            if (w := (cand := current ^ vec).bit_count()) < best_w:
                current, best_w, improved = cand, w, True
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
        best, best_w, combo, prev_gray = c0_int, c0_int.bit_count(), 0, 0
        for g in range(1, 1 << null_dim):
            gray = g ^ (g >> 1)
            flip = gray ^ prev_gray
            combo ^= basis_ints[(flip & -flip).bit_length() - 1]
            prev_gray = gray
            if (w := (cand := c0_int ^ combo).bit_count()) < best_w:
                best, best_w = cand, w
                if best_w == 0:
                    break
        return best

    best, best_w = _greedy_descent(c0_int, basis_ints)
    if null_dim > 1:
        light = sorted(basis_ints, key=int.bit_count)[:pair_limit]
        improved = True
        while improved:
            improved = False
            for i in range(len(light)):
                for j in range(i + 1, len(light)):
                    if (w := (cand := best ^ light[i] ^ light[j]).bit_count()) < best_w:
                        best, best_w, improved = cand, w, True

    for _ in range(n_restarts):
        seed = c0_int
        for vec in random.sample(basis_ints, min(restart_flips, null_dim)):
            seed ^= vec
        cand, w_cand = _greedy_descent(seed, basis_ints)
        if w_cand < best_w:
            best, best_w = cand, w_cand
    return best


def dependency_info(matrix: np.ndarray, selected: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    m, sel = np.asarray(matrix, dtype=bool), np.asarray(selected, dtype=bool)
    num_rows, num_cols = m.shape
    selected_rows, unselected_rows = np.flatnonzero(sel), np.flatnonzero(~sel)
    k = selected_rows.size
    dep = np.zeros(num_rows, dtype=bool)
    dep_matrix = np.zeros((num_rows, num_rows), dtype=bool)
    if k == 0:
        return dep, dep_matrix

    work, comb = m[selected_rows].copy(), np.eye(k, dtype=bool)
    piv_rows, piv_cols, row = [], [], 0
    for col in range(num_cols):
        cand = np.flatnonzero(work[row:, col]) + row
        if cand.size == 0:
            continue
        if (piv := cand[0]) != row:
            work[[row, piv]], comb[[row, piv]] = work[[piv, row]], comb[[piv, row]]
        piv_rows.append(row)
        piv_cols.append(col)
        mask = (np.arange(k) != row) & work[:, col]
        work[mask] ^= work[row]
        comb[mask] ^= comb[row]
        row += 1
        if row == k:
            break

    a_piv = work[piv_rows] if row else np.empty((0, num_cols), dtype=bool)
    comb_piv = comb[piv_rows] if row else np.empty((0, k), dtype=bool)
    basis_ints = [_bool_to_int(r) for r in comb[row:]]

    for idx in unselected_rows:
        v, c = m[idx].copy(), np.zeros(k, dtype=bool)
        for piv_vec, piv_col, coeff_vec in zip(a_piv, piv_cols, comb_piv):
            if v[piv_col]:
                v ^= piv_vec
                c ^= coeff_vec
        if not v.any():
            dep[idx] = True
            dep_matrix[idx, selected_rows] = _int_to_bool(
                _min_weight_rep(_bool_to_int(c), basis_ints), k
            )
    return dep, dep_matrix


def solve_steps(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
    w: int = 64,
) -> tuple[list[str], list[tuple[str, str, list[str]]], np.ndarray]:
    row_index = {name: idx for idx, name in enumerate(row_vars)}
    guess_syms = [
        sym for is_known, sym in zip(initial_known, row_vars)
        if is_known and "out" not in sym
    ]
    indexed_carries = [
        (row_index[out], tuple(row_index[inp] for inp in inputs), out, inputs)
        for out, inputs in carry_ops
    ]
    known = initial_known.copy()
    steps: list[tuple[str, str, list[str]]] = []

    while True:
        while True:
            dep, dep_matrix = dependency_info(full_system, known)
            valid = np.flatnonzero(dep)
            if valid.size == 0:
                break
            row_idx = int(valid[np.argmin(dep_matrix[valid].sum(axis=1))])
            steps.append((
                "xor",
                row_vars[row_idx],
                [row_vars[i] for i in np.flatnonzero(dep_matrix[row_idx])],
            ))
            known[row_idx] = True

        for out_idx, in_indices, out_name, in_names in indexed_carries:
            if not known[out_idx] and all(known[i] for i in in_indices):
                steps.append(("carry", out_name, list(in_names)))
                known[out_idx] = True
                break
        else:
            break

    live = {f"{p}_{i:02d}" for p in ("S1_lo", "S1_hi") for i in range(w)}
    pruned_steps: list[tuple[str, str, list[str]]] = []
    for step in reversed(steps):
        _, out_name, in_names = step
        if out_name in live:
            pruned_steps.append(step)
            live.update(in_names)
    pruned_steps.reverse()

    return guess_syms, pruned_steps, known


def generate_cuda_code(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
    w: int = 64,
) -> str:
    def fmt(name: str) -> str:
        prefix, bit = split_var(name)
        return f"{prefix}[{bit}]"

    guess_syms, steps, _ = solve_steps(full_system, row_vars, carry_ops, initial_known, w=w)
    lines = [f"{fmt(sym)} = guess_bits[{i}];" for i, sym in enumerate(guess_syms)]
    for kind, out_name, in_names in steps:
        args = [fmt(n) for n in in_names]
        if kind == "xor":
            rhs = " ^ ".join(args)
        elif len(args) == 2:
            rhs = f"{args[0]} & {args[1]}"
        elif len(args) == 3:
            a, b, c = args
            rhs = f"(({a} & {b}) | ({b} & {c}) | ({a} & {c}))"
        else:
            raise ValueError(f"Carry expects 2 or 3 inputs, got {len(args)}")
        lines.append(f"{fmt(out_name)} = {rhs};")
    return "\n".join(lines)


def _wrap_items(items: list[str], per_line: int, indent: str) -> str:
    return f",\n{indent}".join(
        ", ".join(items[i : i + per_line]) for i in range(0, len(items), per_line)
    )


def generate_lean_block(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
    w: int = 64,
    a: int = 49,
    b: int = 21,
    c: int = 28,
    d: int = 17,
    namespace: str | None = None,
    lrat_path: str | None = None,
) -> str:
    def var_name(name: str) -> str:
        prefix, bit = split_var(name)
        return f"{LEAN_STEM[prefix]}_{bit}"

    def ref_bit(name: str) -> str:
        prefix, bit = split_var(name)
        stem = LEAN_STEM[prefix]
        return f"{stem}⟨{bit}⟩" if stem in ("ω", "Ω") else f"{stem}_{bit}"

    guess_syms, steps, known = solve_steps(full_system, row_vars, carry_ops, initial_known, w=w)
    row_index = {name: idx for idx, name in enumerate(row_vars)}
    missing = [
        f"{p}_{i:02d}"
        for p in ("S1_lo", "S1_hi")
        for i in range(w)
        if not known[row_index[f"{p}_{i:02d}"]]
    ]
    if missing:
        raise ValueError(
            f"Incomplete derivation; missing target bits: {missing[:8]} (total {len(missing)})"
        )

    n_guess = len(guess_syms)
    guess_items = [
        f"(.{LEAN_STEM[prefix]}, {bit})"
        for prefix, bit in (split_var(s) for s in guess_syms)
    ]
    guess_spec = _wrap_items(guess_items, per_line=8, indent="  ")

    # Skip dead guess bindings so Lean does not emit unused-variable warnings
    used_vars = {f"{p}_{i:02d}" for p in ("S1_lo", "S1_hi") for i in range(w)}
    for _, _, in_names in steps:
        used_vars.update(in_names)

    body_lines = [
        f"  let {var_name(sym)} := g⟨{i}⟩"
        for i, sym in enumerate(guess_syms)
        if sym in used_vars
    ]

    for kind, out_name, in_names in steps:
        if kind == "xor":
            expr = " ⊻ ".join(ref_bit(n) for n in in_names)
        elif kind == "carry":
            args = [ref_bit(n) for n in in_names]
            if len(args) == 2:
                expr = f"{args[0]} ⋀ {args[1]}"
            elif len(args) == 3:
                x, y, cin = args
                expr = f"({x} ⋀ {y}) ⋁ ({cin} ⋀ ({x} ⊻ {y}))"
            else:
                raise ValueError(f"Carry expects 2 or 3 inputs, got {len(args)}")
        else:
            raise ValueError(f"Unknown step kind: {kind}")
        body_lines.append(f"  let {var_name(out_name)} := {expr}")

    lo_bits = _wrap_items([f"l_{i}" for i in range(w)], per_line=16, indent="    ")
    hi_bits = _wrap_items([f"h_{i}" for i in range(w)], per_line=16, indent="    ")
    body_lines.append(f"  (packBits {w} [\n    {lo_bits}\n  ], packBits {w} [\n    {hi_bits}\n  ])")

    body = "\n".join(body_lines)
    tactic = f'bv_check "{lrat_path}"' if lrat_path else "bv_decide"
    ns_open = f"namespace {namespace}\n\n" if namespace else ""
    ns_close = f"\nend {namespace}" if namespace else ""

    return f"""{ns_open}public abbrev guessSpec : List (Reg × Nat) := [
  {guess_spec}
]
public abbrev nGuess : Nat := {n_guess}

@[expose] public def reconstruct (ω Ω : BitVec {w}) (g : BitVec nGuess) : BitVec {w} × BitVec {w} :=
{body}

public def solution : From2NextLongsReconstructor {w} {a} {b} {c} {d} nGuess :=
  mkSolution {w} {a} {b} {c} {d} nGuess guessSpec reconstruct (by
    xoroshiro_prep reconstruct guessSpec
    {tactic}){ns_close}"""


def generate_lean_file(
    blocks: list[str],
    header_import: str = DEFAULT_HEADER_IMPORT,
) -> str:
    joined = "\n\n".join(blocks)
    return f"""module

import Std.Tactic.BVDecide
public import {header_import}

open XoroshiroDSL

set_option maxRecDepth 50000
set_option maxHeartbeats 0

{joined}
"""


def generate_lean_code(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
    w: int = 64,
    a: int = 49,
    b: int = 21,
    c: int = 28,
    d: int = 17,
    header_import: str = DEFAULT_HEADER_IMPORT,
    namespace: str | None = None,
    lrat_path: str | None = None,
) -> str:
    block = generate_lean_block(
        full_system, row_vars, carry_ops, initial_known,
        w=w, a=a, b=b, c=c, d=d,
        namespace=namespace,
        lrat_path=lrat_path,
    )
    return generate_lean_file([block], header_import=header_import)

def main() -> None:
    parser = argparse.ArgumentParser(description="Generate CUDA or Lean 4 solver code.")
    parser.add_argument("--params", default="64,49,21,28,17", help="Comma-separated W,a,b,c,d.")
    parser.add_argument("--matrix", default=None, help="Optional .npz file containing 'state_matrix'.")
    parser.add_argument("--solution", default=DEFAULT_SOLUTION_HEX, help="Hex bitmask of initially known variables.")
    parser.add_argument("--target", choices=("cuda", "lean"), default="cuda", help="Output target language.")
    parser.add_argument("--output", type=Path, default=None, help="Output file path (defaults to stdout).")
    parser.add_argument("--header-import", default=DEFAULT_HEADER_IMPORT, help=f"Lean module import (default: {DEFAULT_HEADER_IMPORT}).")
    parser.add_argument("--namespace", default=None, help="Optional Lean namespace.")
    parser.add_argument("--lrat", default=None, help="Emit bv_check with this LRAT path instead of bv_decide.")
    parser.add_argument("--seed", type=int, default=None, help="RNG seed for min-weight XOR search.")
    args = parser.parse_args()

    if args.seed is not None:
        random.seed(args.seed)

    w, a, b, c, d = map(int, args.params.split(","))
    full_system, row_vars, carry_ops = build_system(w, a, b, c, d, matrix_path=args.matrix)
    initial_known = hex_to_bool_array(args.solution)

    if args.target == "lean":
        code = generate_lean_code(
            full_system, row_vars, carry_ops, initial_known,
            w=w, a=a, b=b, c=c, d=d,
            header_import=args.header_import,
            namespace=args.namespace,
            lrat_path=args.lrat,
        )
    else:
        code = generate_cuda_code(full_system, row_vars, carry_ops, initial_known, w=w)

    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(code + "\n", encoding="utf-8")
    else:
        print(code)


if __name__ == "__main__":
    main()