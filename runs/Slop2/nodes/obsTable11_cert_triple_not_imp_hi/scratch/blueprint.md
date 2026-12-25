# Blueprint: obsTable11_cert_triple_not_imp_hi
Revision: 1

## 1. Statement

Verbatim target:
```lean
theorem obsTable11_cert_triple_not_imp_hi : ∀ c d : Fin 64,
    orMaskList11 (fun r x => x.getLsbD c.val ^^ x.getLsbD d.val ^^ decide (32 ≤ r))
      (fun _ x => ~~~x) 0 obsTable11.toList = BitVec.allOnes 64
```
The definitions come from the parent's definitions block
(`nodes/decorationObs_1_1_props/proof_scaffold.lean`):
- `obsTable11 : Vector u64 64` is a literal table of 64 words. `T[r]` stands for `decorationObs 1 1 (seed64 r)`, but
  this lemma needs only the literal values.
- `orMaskList11 p f r xs` folds over the list. Starting at index `r`, it ORs in `f k x` for every element `x` at position `k`
  with `p k x = true`. The empty list gives `0#64`.

In plain terms, the statement says: for all `c, d, i ∈ {0..63}` there is a row `r` with
`T[r]_c ⊕ T[r]_d ⊕ [32 ≤ r] = 1` and `T[r]_i = 0`. The plan proves exactly the formal statement.

**Calibration.** This is a closed, decidable certificate about literal data. It has no
mathematical content beyond evaluation. It is comparable to the `cN` certificate (128 passes) that the
parent already closes inline with `decide +kernel`, but 32 times larger (64·64 = 4096 passes, each a
fold of 64 bitvector steps). It is one step, so the plan has no children.

## 2. Strategy

Kernel evaluation. `Fin 64` has a `Decidable (∀ c : Fin 64, P c)` instance (via `Nat.decidableBallLT`),
`BitVec` equality is decidable, and every ingredient (`orMaskList11`, `getLsbD`, `~~~`, `|||`,
the literal table) reduces in the kernel. So `decide +kernel` closes it. The one practical point
is heartbeats. The parent's prover measured that this certificate **must be its own
top-level declaration**. Nested inside a `have`, its kernel work is charged to the enclosing
declaration and exceeds the default 200000 heartbeats. As a standalone `theorem … := by decide
+kernel` it checks in about 10 s (`nodes/decorationObs_1_1_props/scratch/probe_top.lean`, verifier
result `is_valid: true`; also `probe_children.lean`, all three sibling certificates in about 77 s).

## 3. Proof

1. [s1] [ELEM] Close the goal with `decide +kernel` as the entire proof body of the top-level
   declaration `obsTable11_cert_triple_not_imp_hi`.

   Correctness: Section 4 checks by brute force that the decided proposition is true for all
   4096 pairs `(c, d)`, so the kernel's `Decidable.decide` evaluates to `true`. Termination and
   cost: each pass is a structural recursion over a 64-element list with constant-size
   `BitVec 64` operations, which is the shape the parent prover measured at about 10 s total.

   Fallback, to be used only if the verifier reports a heartbeat or kernel deep-recursion error. Prefix the declaration with
   `set_option maxHeartbeats 0 in` (or `set_option maxRecDepth 100000 in`) and keep `decide
   +kernel`. As a second resort, split the outer quantifier into four 16-wide batches of `c` as
   in the parent's `hb00…hb48` pattern: four auxiliary top-level `decide +kernel` lemmas
   `∀ c : Fin 16, ∀ d : Fin 64, P (obsBatchIdx11 base _ c) d` for base ∈ {0,16,32,48}, then
   recombine with the same `by_cases r.val < 16 / < 32 / < 48` index transport that
   `decorationObs_1_1_props` already uses for `hT`. Neither fallback changes the mathematics.

## 4. Supporting Evidence & Positive Test Cases

`scratch/check_cert.py` parses `obsTable11` directly from the parent's live
`proof_scaffold.lean`, so it uses the same table that Lean uses. It then evaluates `orMaskList11` with
Lean's exact semantics (index starts at 0, the predicate gets the list position `r`, and `f` = bitwise complement):

- `table[0] = 0xa7b093feab808800`, `table[63] = 0xaeb59e2ee1f8a540`, matching the scaffold.
- **Failures over all 4096 `(c, d)`: 0.**
- Fewest selected rows (`T_c ⊕ T_d ⊕ hi = 1`) over all `(c,d)`: 18.
- Fewest witness rows over all 262144 triples `(c,d,i)`: 4. Every bit is covered with margin.
- Diagonal `c = d = 5`: the predicate becomes `[32 ≤ r]`, and the complements of rows 32..63 OR to
  `0xffffffffffffffff`.
- Explicit witness for `(c,d,i) = (0,1,2)`: `r = 1`, `T[1] = 0x85f052765e32b1c1`. Bits 0 and 1 are `1, 0`,
  hi = 0, so the predicate is `1`. Bit 2 of `...c1` (= `1100 0001`) is `0`. ✓

The parent planner's independent `verify_props11.py` (a Python port of `Minecraft/Reference.lean`)
also reports 4096 passes for this certificate. The parent prover's Lean probe `probe_top.lean`
(`theorem X1 : <this statement> := by decide +kernel`) compiled with `is_valid: true`.

## 5. Adversarial Refutation & Falsification Attempts

- **Diagonal `c = d`.** XOR cancels, and only the `hi` rows count. This is covered by the brute force, and the c=d=5 case is shown above.
- **Off-by-one in `r`.** `orMaskList11 … 0` starts the index at 0. A shift of the index by 1 would move row
  31/32 across the `hi` boundary. The script uses `enumerate` from 0, which matches the `| r, x :: xs` /
  `(r + 1)` recursion.
- **Operator precedence of `^^`.** It is associative, so `(a ^^ b) ^^ h = a ^^ (b ^^ h)` and the grouping does
  not matter.
- **Table drift.** The table is read from the live parent scaffold rather than retyped.
- **Nesting trap.** Inlined into a `have`, the step fails on heartbeats. This is why it is its own node. The prover must
  keep it a top-level declaration.

## 6. Freshness & Anti-Recycling Audit

No children and no citations of unproved nodes. §6 of the context lists no retired decompositions.

## 7. Open Risks

- Kernel time on the verifier machine could differ from the parent's measurement. The fallbacks in s1
  only add `set_option`s or split by `c`, and both are mechanical.
