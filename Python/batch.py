#!/usr/bin/env python3
import argparse
import random
import re
from pathlib import Path

from codegen import *

BATCH_RE = re.compile(r"config-(\d+)-from2next-rand(\d+)-(\d+)-(\d+)-(\d+)-(\d+)\.npz")


def generate_batch(
    batch_path: Path,
    out_dir: Path,
    header_import: str = DEFAULT_HEADER_IMPORT,
    lrat_dir: Path | None = None,
    namespace: str | None = None,
    group_max_w: int = 48,
    group_name: str = "Small",
) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    lines = [ln.strip() for ln in batch_path.read_text(encoding="utf-8").splitlines() if ln.strip()]

    small_blocks: list[tuple[int, str, str]] = []  # (w, mod_name, block)

    for header, result in zip(lines[0::2], lines[1::2]):
        m = BATCH_RE.search(header)
        if not m:
            raise ValueError(f"Unrecognized header line: {header!r}")
        cfg = m.group(1)
        w, a, b, c, d = map(int, m.groups()[1:])
        parts = [p.strip() for p in result.split(";")]
        claimed_k = int(parts[1].split()[1])
        sol_hex = parts[-1]

        full_system, row_vars, carry_ops = build_system(w, a, b, c, d)
        initial_known = hex_to_bool_array(sol_hex)

        mod_name = f"Rand{w}_{a}_{b}_{c}_{d}_{cfg}"
        lrat = str(lrat_dir / f"{mod_name}.lrat") if lrat_dir else None
        ns = f"{namespace}.{mod_name}" if namespace else mod_name

        block = generate_lean_block(
            full_system, row_vars, carry_ops, initial_known,
            w=w, a=a, b=b, c=c, d=d,
            namespace=ns,
            lrat_path=lrat,
        )
        assert f"public abbrev nGuess : Nat := {claimed_k}" in block, (
            f"{mod_name}: mask guess count does not match claimed k={claimed_k}"
        )

        if w <= group_max_w:
            small_blocks.append((w, mod_name, block))
        else:
            out_file = out_dir / f"{mod_name}.lean"
            out_file.write_text(
                generate_lean_file([block], header_import=header_import),
                encoding="utf-8",
            )
            print(f"Wrote {out_file} (W={w}, k={claimed_k})")

    if small_blocks:
        small_blocks.sort(key=lambda item: (item[0], item[1]))
        out_file = out_dir / f"{group_name}.lean"
        out_file.write_text(
            generate_lean_file([b for _, _, b in small_blocks], header_import=header_import),
            encoding="utf-8",
        )
        print(f"Wrote {out_file} ({len(small_blocks)} configs, W<={group_max_w})")


def main() -> None:
    parser = argparse.ArgumentParser(description="Batch-generate Lean 4 solver modules.")
    parser.add_argument("batch", type=Path, help="Batch file of config/solution pairs.")
    parser.add_argument("--out-dir", type=Path, default=Path("Generated"), help="Output directory (default: Generated).")
    parser.add_argument("--header-import", default=DEFAULT_HEADER_IMPORT, help=f"Lean module import (default: {DEFAULT_HEADER_IMPORT}).")
    parser.add_argument("--lrat-dir", type=Path, default=None, help="Optional directory of .lrat files.")
    parser.add_argument("--namespace", default=None, help="Optional parent Lean namespace.")
    parser.add_argument("--seed", type=int, default=None, help="RNG seed for min-weight XOR search.")
    args = parser.parse_args()

    if args.seed is not None:
        random.seed(args.seed)

    generate_batch(
        args.batch,
        args.out_dir,
        header_import=args.header_import,
        lrat_dir=args.lrat_dir,
        namespace=args.namespace,
    )


if __name__ == "__main__":
    main()