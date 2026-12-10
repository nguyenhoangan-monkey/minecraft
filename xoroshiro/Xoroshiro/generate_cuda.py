#!/usr/bin/env python3
import argparse
import random
from pathlib import Path
import numpy as np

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

ROW_ORDER = ["S1_lo", "S1_hi", "S2_lo", "S2_hi", "S1_ca", "S1_is", "S1_cb", "S1_out", "S2_ca", "S2_is", "S2_cb", "S2_out"]
COL_ORDER = ["S1_lo", "S1_hi", "S1_ca", "S1_cb", "S2_ca", "S2_cb"]
STATES = ("S1", "S2")


def build_variable_lists() -> tuple[list[str], list[str]]:
    return (
        [f"{p}_{b:02d}" for p in ROW_ORDER for b in range(63, -1, -1)],
        [f"{p}_{b:02d}" for p in COL_ORDER for b in range(63, -1, -1)],
    )


def build_addition_relations() -> tuple[list[tuple[str, ...]], list[tuple[str, tuple[str, ...]]]]:
    lo, hi, ca, is_, cb, out = ([f"{s}_{i:02d}" for i in range(64)] for s in ("lo", "hi", "ca", "is", "cb", "out"))
    is_rot = is_[47:] + is_[:47]
    first_lin, first_nonlin, second_lin, second_nonlin = [], [], [], []
    for i in range(64):
        c1 = (ca[i - 1],) if i else ()
        c2 = (cb[i - 1],) if i else ()
        first_lin.append((is_[i], *c1, lo[i], hi[i]))
        first_nonlin.append((ca[i], (*c1, lo[i], hi[i])))
        second_lin.append((out[i], *c2, is_rot[i], lo[i]))
        second_nonlin.append((cb[i], (*c2, is_rot[i], lo[i])))
    carry_ops = [(f"{st}_{y}", tuple(f"{st}_{x}" for x in xs)) for st in STATES for y, xs in first_nonlin + second_nonlin]
    return first_lin + second_lin, carry_ops


def build_linear_system(matrix_path: str | Path, row_vars: list[str], col_vars: list[str], linear_relations: list[tuple[str, ...]]) -> np.ndarray:
    with np.load(matrix_path) as data:
        state_mat = data["state_matrix"]
    first_state = np.eye(128, dtype=np.uint8)
    both_states = np.vstack([first_state, (state_mat @ first_state.T).T % 2]).astype(bool)

    full_system = np.zeros((len(row_vars), len(col_vars)), dtype=bool)
    full_system[:both_states.shape[0], :both_states.shape[1]] = both_states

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
    clean = hex_string.strip().removeprefix("0x").removeprefix("0X")
    try:
        raw_bytes = bytes.fromhex(clean)
    except ValueError as exc:
        raise ValueError(f"Invalid hex string: {hex_string}") from exc
    return np.unpackbits(np.frombuffer(raw_bytes, dtype=np.uint8)).astype(bool)


def _bool_to_int(arr: np.ndarray) -> int:
    return sum(1 << int(i) for i in np.flatnonzero(arr))


def _int_to_bool(n: int, length: int) -> np.ndarray:
    return np.fromiter(((n >> i) & 1 for i in range(length)), count=length, dtype=bool)


def _greedy_descent(seed: int, seed_w: int, basis_ints: list[int]) -> tuple[int, int]:
    current, best_w, improved = seed, seed_w, True
    while improved:
        improved = False
        for vec in basis_ints:
            if (w := (cand := current ^ vec).bit_count()) < best_w:
                current, best_w, improved = cand, w, True
    return current, best_w


def _min_weight_rep(c0_int: int, basis_ints: list[int], exhaustive_limit: int = 24, pair_limit: int = 50, n_restarts: int = 3, restart_flips: int = 2) -> int:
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

    best, best_w = _greedy_descent(c0_int, c0_int.bit_count(), basis_ints)
    if null_dim > 1:
        light = sorted(basis_ints, key=lambda x: x.bit_count())[:pair_limit]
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
        cand, w_cand = _greedy_descent(seed, seed.bit_count(), basis_ints)
        if w_cand < best_w:
            best, best_w = cand, w_cand
    return best


def dependency_info(matrix: np.ndarray, selected: np.ndarray) -> tuple[np.ndarray, np.ndarray, int]:
    m, sel = np.asarray(matrix, dtype=bool), np.asarray(selected, dtype=bool)
    num_rows, num_cols = m.shape
    selected_rows, unselected_rows = np.flatnonzero(sel), np.flatnonzero(~sel)
    k = selected_rows.size
    dep = np.zeros(num_rows, dtype=bool)
    dep_matrix = np.zeros((num_rows, num_rows), dtype=bool)
    if k == 0:
        return dep, dep_matrix, 0

    dep_matrix[selected_rows, selected_rows] = True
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
            dep_matrix[idx, selected_rows] = _int_to_bool(_min_weight_rep(_bool_to_int(c), basis_ints), k)
    return dep, dep_matrix, row


def min_weight_dependent_row(dep_matrix: np.ndarray, dep: np.ndarray) -> int | None:
    valid = np.flatnonzero(dep)
    return None if valid.size == 0 else int(valid[np.argmin(dep_matrix[valid].sum(axis=1))])


def solve_steps(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
) -> tuple[list[str], list[str], list[tuple[str, str, list[str]]], np.ndarray]:
    row_index = {name: idx for idx, name in enumerate(row_vars)}
    guess_syms = [sym for is_known, sym in zip(initial_known, row_vars) if is_known and "out" not in sym]
    out_syms = [sym for is_known, sym in zip(initial_known, row_vars) if is_known and "out" in sym]
    indexed_carries = [(row_index[out], tuple(row_index[inp] for inp in inputs), out, inputs) for out, inputs in carry_ops]
    known = initial_known.copy()
    steps: list[tuple[str, str, list[str]]] = []

    while True:
        while True:
            dep, dep_matrix, _ = dependency_info(full_system, known)
            if (row_idx := min_weight_dependent_row(dep_matrix, dep)) is None:
                break
            steps.append(("xor", row_vars[row_idx], [row_vars[i] for i in np.flatnonzero(dep_matrix[row_idx])]))
            known[row_idx] = True

        for out_idx, in_indices, out_name, in_names in indexed_carries:
            if not known[out_idx] and all(known[i] for i in in_indices):
                steps.append(("carry", out_name, list(in_names)))
                known[out_idx] = True
                break
        else:
            break

    # Backward liveness pass: keep only steps that contribute to S1_lo or S1_hi
    live = {f"{p}_{b:02d}" for p in ("S1_lo", "S1_hi") for b in range(64)}
    pruned_steps: list[tuple[str, str, list[str]]] = []
    for step in reversed(steps):
        _, out_name, in_names = step
        if out_name in live:
            pruned_steps.append(step)
            live.update(in_names)
    pruned_steps.reverse()

    return guess_syms, out_syms, pruned_steps, known


def split_var(name: str) -> tuple[str, int]:
    prefix, suffix = name.rsplit("_", 1)
    if not suffix.isdigit():
        raise ValueError(f"Variable name must end with a numeric index: {name!r}")
    return prefix, int(suffix)


def format_var(name: str) -> str:
    prefix, bit = split_var(name)
    return f"{prefix}[{bit}]"

def format_xor_cuda(output_name: str, input_names: list[str]) -> str:
    return f"{format_var(output_name)} = {' ^ '.join(format_var(n) for n in input_names)};"


def format_carry_cuda(output_name: str, input_names: list[str]) -> str:
    match [format_var(n) for n in input_names]:
        case [a, b]:
            rhs = f"{a} & {b}"
        case [a, b, c]:
            rhs = f"(({a} & {b}) | ({b} & {c}) | ({a} & {c}))"
        case args:
            raise ValueError(f"Carry expects 2 or 3 inputs, got {len(args)}")
    return f"{format_var(output_name)} = {rhs};"


def generate_cuda_lines(full_system: np.ndarray, row_vars: list[str], carry_ops: list[tuple[str, tuple[str, ...]]], initial_known: np.ndarray) -> list[str]:
    guess_syms, _, steps, _ = solve_steps(full_system, row_vars, carry_ops, initial_known)
    lines = [f"{format_var(sym)} = guess_bits[{i}];" for i, sym in enumerate(guess_syms)]
    for kind, out_name, in_names in steps:
        lines.append(format_xor_cuda(out_name, in_names) if kind == "xor" else format_carry_cuda(out_name, in_names))
    return lines




# Lean 1-char stems (lowercase = S1, uppercase = S2):
#   l/L = lo, h/H = hi, a/A = carry1 (ca), s/S = sum (is), b/B = carry2 (cb), ω/Ω = out
LEAN_STEM = {
    "S1_lo": "l", "S1_hi": "h", "S1_ca": "a", "S1_is": "s", "S1_cb": "b", "S1_out": "ω",
    "S2_lo": "L", "S2_hi": "H", "S2_ca": "A", "S2_is": "S", "S2_cb": "B", "S2_out": "Ω",
}
SUB_DIGITS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def lean_var(name: str) -> str:
    prefix, bit = split_var(name)
    return f"{LEAN_STEM[prefix]}{str(bit).translate(SUB_DIGITS)}"


def lean_hint(name: str) -> tuple[str, int]:
    prefix, bit = split_var(name)
    return f".{LEAN_STEM[prefix]}", bit


def _lean_pack64(prefix: str) -> str:
    return " ++\n   ".join(
        f"pack8 {' '.join(lean_var(f'{prefix}_{b:02d}') for b in range(hi - 7, hi + 1))}"
        for hi in range(63, -1, -8)
    )


CHUNK_SIZE = 100


def _tuple_expr(names: list[str]) -> str:
    if not names:
        return "()"
    if len(names) == 1:
        return names[0]
    chunks = [", ".join(names[i : i + 8]) for i in range(0, len(names), 8)]
    formatted = ",\n    ".join(chunks)
    return f"(\n    {formatted}\n  )"


def _pack64_vars(prefix: str) -> list[str]:
    return [lean_var(f"{prefix}_{b:02d}") for b in range(64)]


def generate_lean_code(
    full_system: np.ndarray,
    row_vars: list[str],
    carry_ops: list[tuple[str, tuple[str, ...]]],
    initial_known: np.ndarray,
) -> str:
    guess_syms, out_syms, steps, known = solve_steps(full_system, row_vars, carry_ops, initial_known)
    row_index = {name: idx for idx, name in enumerate(row_vars)}
    missing = [f"{p}_{b:02d}" for p in ("S1_lo", "S1_hi") for b in range(64) if not known[row_index[f"{p}_{b:02d}"]]]
    if missing:
        raise ValueError(f"Incomplete derivation; missing target bits: {missing[:8]} (total {len(missing)})")

    guess_items = [
        f"({reg}, {bit})" for reg, bit in (lean_hint(s) for s in guess_syms)
    ]
    guess_chunks = [
        ", ".join(guess_items[i : i + 8]) for i in range(0, len(guess_items), 8)
    ]
    guess_spec = ",\n    ".join(guess_chunks)
    out_set = set(out_syms)

    def ref(s: str) -> str:
        if s in out_set:
            stem, bit = split_var(s)
            return f"{LEAN_STEM[stem]} {bit}"
        return lean_var(s)

    # Each item is (var_name, rhs_expr, referenced_internal_var_names)
    items: list[tuple[str, str, list[str]]] = []

    for i, sym in enumerate(guess_syms):
        vname = lean_var(sym)
        items.append((vname, f"g {i}", []))

    for kind, out_name, in_names in steps:
        vname = lean_var(out_name)
        used_vars = [lean_var(n) for n in in_names if n not in out_set]
        if kind == "xor":
            expr = " ^^ ".join(ref(n) for n in in_names)
        else:
            args = [ref(n) for n in in_names]
            if len(args) == 2:
                expr = f"{args[0]} && {args[1]}"
            elif len(args) == 3:
                a, b, c = args
                expr = f"({a} && {b}) || ({c} && ({a} ^^ {b}))"
            else:
                raise ValueError(f"Carry expects 2 or 3 inputs, got {len(args)}")
        items.append((vname, expr, used_vars))

    chunks = [items[i : i + CHUNK_SIZE] for i in range(0, len(items), CHUNK_SIZE)]
    num_chunks = len(chunks)

    # Collect variables used in each chunk and in the final return
    final_used = set(_pack64_vars("S1_lo") + _pack64_vars("S1_hi"))
    chunk_used: list[set[str]] = [
        {u for _, _, used in chunk for u in used}
        for chunk in chunks
    ]

    # Compute variables needed after chunk c (in chunks > c or final return)
    later_used: list[set[str]] = []
    for c in range(num_chunks):
        after = set(final_used)
        for later_c in range(c + 1, num_chunks):
            after |= chunk_used[later_c]
        later_used.append(after)

    # Track all variables defined in chunks <= c in definition order
    defined_so_far: list[str] = []
    stage_defs: list[str] = []
    reconstruct_calls: list[str] = []

    for c, chunk in enumerate(chunks):
        # Inputs to stage c: variables defined in earlier stages that are used in stage c or later
        needed_now_or_later = chunk_used[c] | later_used[c]
        stage_params = [v for v in defined_so_far if v in needed_now_or_later]

        for vname, _, _ in chunk:
            defined_so_far.append(vname)

        # Outputs of stage c: variables defined up to chunk c that are used after chunk c
        stage_outs = [v for v in defined_so_far if v in later_used[c]]

        param_binder = f" ({' '.join(stage_params)} : Bool)" if stage_params else ""
        stage_lines = [f"  have {vname} := {expr}" for vname, expr, _ in chunk]
        stage_lines.append(f"  {_tuple_expr(stage_outs)}")

        # lazy lol
        if stage_params:
            param_chunks = [
                " ".join(stage_params[i : i + 8])
                for i in range(0, len(stage_params), 8)
            ]
            joined_params = "\n    ".join(param_chunks)
            param_binder = f" ({joined_params} : Bool)"
        else:
            param_binder = ""

        base_params = "ω Ω g" if c == 0 else "ω Ω"
        body = "\n".join(stage_lines)
        stage_defs.append(
            f"@[expose] public def reconstructStage{c}\n"
            f"    ({base_params} : Nat → Bool){param_binder} :=\n"
            f"{body}"
        )

        raw_args = (["ω", "Ω", "g"] if c == 0 else ["ω", "Ω"]) + stage_params
        arg_chunks = [" ".join(raw_args[i : i + 8]) for i in range(0, len(raw_args), 8)]
        call_args = "\n    ".join(arg_chunks)

        if not stage_outs:
            reconstruct_calls.append(f"  let () := reconstructStage{c} {call_args}")
        elif len(stage_outs) == 1:
            reconstruct_calls.append(f"  let {stage_outs[0]} := reconstructStage{c} {call_args}")
        else:
            chunks = [", ".join(stage_outs[i : i + 8]) for i in range(0, len(stage_outs), 8)]
            formatted_outs = ",\n    ".join(chunks)
            reconstruct_calls.append(
                f"  let (\n    {formatted_outs}\n  ) := reconstructStage{c} {call_args}"
            )

    stages_block = "\n\n".join(stage_defs)
    calls_block = "\n".join(reconstruct_calls)

    def _format_pack64(name: str) -> str:
        parts = _lean_pack64(name).split(" ++ ")
        chunks = [" ++ ".join(parts[i : i + 2]) for i in range(0, len(parts), 2)]
        return " ++\n    ".join(chunks)
    
    return f"""module

public inductive Reg | l | h | a | s | b | ω | L | H | A | S | B | Ω
deriving Repr, DecidableEq

@[expose] public def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  BitVec.cons b7 (BitVec.cons b6 (BitVec.cons b5 (BitVec.cons b4
  (BitVec.cons b3 (BitVec.cons b2 (BitVec.cons b1 (BitVec.cons b0 0#0)))))))

@[expose] public def guessSpec : List (Reg × Nat) := [
    {guess_spec}
]
public abbrev nGuess : Nat := guessSpec.length

{stages_block}

@[expose] public def reconstruct (ω Ω : BitVec 64) (g : BitVec nGuess) : BitVec 64 × BitVec 64 :=
  let ω := ω.getLsbD
  let Ω := Ω.getLsbD
  let g := g.getLsbD
{calls_block}
  ({_format_pack64("S1_lo")},
   {_format_pack64("S1_hi")})
"""


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate CUDA or Lean 4 solver statements.")
    parser.add_argument("--matrix", default=DEFAULT_MATRIX_PATH, help=f"Path to .npz file containing 'state_matrix' (default: {DEFAULT_MATRIX_PATH})")
    parser.add_argument("--solution", default=DEFAULT_SOLUTION_HEX, help="Hex bitmask of initially known variables.")
    parser.add_argument("--target", choices=("cuda", "lean"), default="cuda", help="Output target language.")
    parser.add_argument("--output", type=Path, default=None, help="Output file path (defaults to stdout).")
    parser.add_argument("--seed", type=int, default=None, help="RNG seed for min-weight search.")
    args = parser.parse_args()

    if args.seed is not None:
        random.seed(args.seed)

    row_vars, col_vars = build_variable_lists()
    linear_relations, carry_ops = build_addition_relations()
    full_system = build_linear_system(args.matrix, row_vars, col_vars, linear_relations)
    initial_known = hex_to_bool_array(args.solution)

    if args.target == "lean":
        code = generate_lean_code(full_system, row_vars, carry_ops, initial_known)
    else:
        code = "\n".join(generate_cuda_lines(full_system, row_vars, carry_ops, initial_known))

    args.output.write_text(code + "\n", encoding="utf-8") if args.output is not None else print(code)


if __name__ == "__main__":
    main()