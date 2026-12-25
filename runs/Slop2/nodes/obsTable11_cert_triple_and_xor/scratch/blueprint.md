# Blueprint: obsTable11_cert_triple_and_xor
Revision: 1

## 1. Statement

Target (verbatim, context §2):
```lean
theorem obsTable11_cert_triple_and_xor : ∀ p q : Fin 64, p ≠ q →
    orMaskList11 (fun _ x => x.getLsbD p.val != x.getLsbD q.val) (fun _ x => x)
      0 obsTable11.toList = BitVec.allOnes 64
```
Plain mathematics. Let `T[0..63]` be the 64 literal 64-bit words of `obsTable11` (parent
scaffold definitions block, `nodes/decorationObs_1_1_props/proof_scaffold.lean`). For bit
positions `p ≠ q`, let `R(p,q) = { r : bit p of T[r] ≠ bit q of T[r] }`. The claim is
`OR_{r ∈ R(p,q)} T[r] = 0xffffffffffffffff` for every one of the 64·63 = 4032 ordered pairs.
That is: every output bit `i` is set on some table row on which bits `p` and `q` differ.
`orMaskList11 pr f 0 xs` folds over `xs` with index counter `r` and ORs `f r x` into the
result when `pr r x` holds. Here `f` is the identity and `pr` ignores the index.

The plan proves exactly this statement. Nothing is weakened.

**Calibration.** This is a closed decidable statement about literal data. It contains no
mathematical idea. It is the same kind of fact as the sibling certificates `cP` and `cN` that
the parent closes by `decide +kernel`, only bigger (4032 orMask passes of 64 rows each, about
258k row steps). It is one step, not a decomposition. The only risk is kernel time and
heartbeats, and the parent's prover already measured both (see §4).

## 2. Strategy

Kernel evaluation. `Fin 64` has decidable `∀`, `p ≠ q` is decidable, and `BitVec 64` has
decidable equality. So `decide +kernel` makes the kernel reduce the `Decidable` instance:
it runs all 4032 orMask folds over the literal table and compares each result with
`allOnes 64`. This must be a top-level declaration (it is one: the target lemma itself). The
parent's prover measured that inside a `have` the kernel work is charged to the enclosing
declaration and goes over 200000 heartbeats, but as a standalone `lemma … := by decide +kernel`
it checks.

## 3. Proof

1. [s1] [ELEM] Close the goal by `decide +kernel`.

   The proof body is `by decide +kernel`. No `native_decide`, no extra axioms. The
   `Decidable` instance is `Nat.decidableBallLT`/`Fin` forall-decidability for the two
   quantifiers, `instDecidableNot` for the implication premise `p ≠ q`, and BitVec's `DecEq`
   for the equation. The kernel evaluates `orMaskList11` by structural recursion on the
   64-element list `obsTable11.toList`. `Vector.toList` of a `#v[...]` literal reduces to
   the array's list. `BitVec.getLsbD`, `!=` on `Bool`, `|||` and equality reduce on
   literals through GMP-accelerated `Nat` operations (`Nat.testBit`, `Nat.lor`, `Nat.beq`).

   Evidence that this compiles: the parent's prover compiled exactly this statement with
   exactly this proof in `nodes/decorationObs_1_1_props/scratch/probe_children.lean`
   (lines 252-255), together with the two sibling certificates, in about 77 s for the whole
   file (parent `scratch/prover_log.md`, `[PROBE] probe_children.lean` line). Its definitions
   block is the same as the parent scaffold's (I checked that the 64 table literals are
   identical, §4).

   **Fallback, only if the verifier times out on the single declaration** (for example
   because the time limit differs from the probe's). Split on the first index into four
   batches with their own top-level lemmas. Write
   `obsXorBatchIdx (base : ℕ) (h : base + 16 ≤ 64) (r : Fin 16) : Fin 64 := ⟨base + r.val, _⟩`
   (or reuse `obsBatchIdx11`, already in the definitions block), and prove
   ```
   lemma obsTable11_cert_xor_b{0,16,32,48} : ∀ (r : Fin 16) (q : Fin 64),
       obsBatchIdx11 base (by decide) r ≠ q →
       orMaskList11 (fun _ x => x.getLsbD (obsBatchIdx11 base (by decide) r).val != x.getLsbD q.val)
         (fun _ x => x) 0 obsTable11.toList = BitVec.allOnes 64 := by decide +kernel
   ```
   Each is about 1008 passes, a quarter of the work. Then prove the target with
   `intro p q hpq`, the case split `p.val < 16 / < 32 / < 48` and
   `p = obsBatchIdx11 base _ ⟨p.val - base, by omega⟩` via `Fin.ext (by simp [obsBatchIdx11]; omega)`,
   exactly as the parent's `hT` step does. Then `rw` and apply the batch lemma. This glue is
   cheap (no kernel evaluation), so it fits inside the target's heartbeats. A further
   fallback is `set_option maxHeartbeats 0 in` or a larger value on the declaration.

## 4. Supporting Evidence & Positive Test Cases

- `scratch/check_xor.py` re-reads the 64 literals of `obsTable11` and evaluates the exact
  semantics: for each ordered pair `p ≠ q` it ORs the rows `x` with `bit p x ≠ bit q x`.
  Output:
  ```
  pairs 4032 bad 0 []
  min #selected rows 19 at (5, 54)
  diag p=q=3 mask 0x0
  ```
  So all 4032 masks are all ones. Every pair selects at least 19 rows. The hardest pair is
  `(5, 54)`.
- The 64 literals in `probe_children.lean` (where the compile was measured) and in the
  current parent `proof_scaffold.lean` are identical (Python comparison: `64 64 True`). The
  `orMaskList11` definition in the scaffold is the same 3-line structural recursion.
- The parent planner's Python port of the reference implementation independently reported
  `triple_and_xor_not_zero (with p ≠ q): 4032 passes` (parent `findings.md`, Revision 1).
- Compile measurement (parent prover): `decide +kernel` on this exact lemma succeeds as a
  standalone declaration. The comparable 4096-pass `obsTable11_cert_triple_not_imp_hi`
  checks in about 10 s alone (`probe_top.lean`).

## 5. Adversarial Refutation & Falsification Attempts

- **Diagonal `p = q`.** Then no row is selected and the mask is `0x0` (checked for `p = q = 3`
  in the script). So the hypothesis `p ≠ q` is necessary, and it is present in the statement.
  `decide` handles the implication: on the diagonal the premise is false and the check is
  skipped.
- **Weak pairs.** The pair with the fewest selected rows, `(5, 54)`, still selects 19 rows and
  covers all 64 bits. No pair is close to failing.
- **Low bits 0-4.** For these, `low5` says `o_j = w_j`, so they are seed bits. The pairs `(j, k)`
  with `j, k < 5` are covered by the script and pass.
- **Kernel-time failure.** This is the only realistic risk. The `have` form fails on
  heartbeats, which is why the lemma is standalone. The batching fallback in [s1] cuts the
  cost per declaration by 4x.
- **Index arithmetic.** The predicate ignores the index `r`, so starting at `0` vs `1` doesn't
  matter.

## 6. Freshness & Anti-Recycling Audit

No prior decomposition attempts on this node (§5/§6 of context are empty). The plan proposes
no `[LEMMA]` children and cites no unproved sibling. The fallback batch lemmas are local
top-level helpers inside this node's own proof, not graph children.

## 7. Open Risks

- [s1] depends on the verifier's time limit allowing about 20-40 s of kernel reduction for a
  single declaration. If it does not, use the 4-batch fallback.
- If the verifier's definitions block differs from the probe's (for example `orMaskList11`
  marked irreducible or the table changed), `decide +kernel` still works because the kernel
  ignores reducibility hints. A changed table would need the Python check rerun.
