# Blueprint: obsTable11_cert_triple_and_sep6
Revision: 1

## 1. Statement

For every pair of bit positions `i, p ∈ {0,…,63}`, let

- `m6(i,p)  = OR of the rows x of sep6Obs11 (6 literal u64 values) with bit i and bit p both set`,
- `m64(i,p) = OR of the rows x of obsTable11 (64 literal u64 values) with bit i and bit p both set`

(`orMaskList11 pred id 0 rows`, empty OR = `0#64`). The claim is `m6(i,p) &&& ~~~m64(i,p) = 0#64`:
every bit `q` that is set on some `sep6` row having bits `i, p` set is also set on some table row
having bits `i, p` set. This is exactly the formal signature; no change.

Calibration: this is a closed, decidable statement about two literal tables with 4096 instances,
each costing 70 row tests. It is a pure kernel computation, comparable to the sibling certificates
`obsTable11_cert_triple_not_imp_hi` / `obsTable11_cert_triple_and_xor` (same shape, same size).
It does not split into separable mathematical claims; it is "one computation". Zero children.

## 2. Strategy

Close it by kernel evaluation: `decide +kernel` as a **standalone top-level declaration**.
`∀ i p : Fin 64` is decidable via `Nat.decidableBallLT`/`Fin` instances, the body is a `BitVec`
equality (`DecidableEq (BitVec 64)`), and all data (`obsTable11`, `sep6Obs11`, `orMaskList11`)
are concrete computable definitions with structural recursion, so the kernel reduces it to `true`.
No reasoning is needed; the soundness/completeness glue that turns this into `triple_and_sep6`
already lives in the parent's proof block.

## 3. Proof

1. [s1] [ELEM] Prove the statement with `by decide +kernel`, stated as its own top-level
   `theorem` (not a `have` inside another proof).

   Why this works: the proposition is `∀ i : Fin 64, ∀ p : Fin 64, E i p = 0#64` where `E i p`
   is a closed `BitVec 64` term built from `orMaskList11` (structural recursion on a `List u64`
   obtained by `Vector.toList` of a `#v[...]` literal), `getLsbD`, `&&`, `&&&`, `~~~`. The kernel
   evaluates the `Decidable` instance by GMP-accelerated `Nat` arithmetic on the BitVec
   representations; the Python port in §4 confirms the value is `true` in all 4096 cases.

   Measured (parent node, `decorationObs_1_1_props/findings.md`, "Prover attempt 1"):
   `decorationObs_1_1_props/scratch/probe_children.lean` closed all three sibling certificates,
   including this exact statement, with bare `by decide +kernel`, about 77 s total. The same
   kind of certificate nested in a `have` exceeds the default 200000 heartbeats because kernel
   work is charged to the enclosing declaration — hence "standalone" is load-bearing.

   Fallbacks, in order, if the verifier times out or runs out of heartbeats:
   (a) prefix `set_option maxHeartbeats 0 in` (or a larger finite value) on the theorem;
   (b) batch the outer index: four standalone auxiliary lemmas
       `∀ i : Fin 16, ∀ p : Fin 64, E (base + i) p = 0#64` for `base ∈ {0,16,32,48}`
       (same idiom as the parent's `obsBatchIdx11`), each by `decide +kernel`, then the main
       theorem by `intro i p` and a case split `i.val < 16 / < 32 / < 48 / else` with
       `Fin.ext (by simp [obsBatchIdx11]; omega)` exactly as in the parent's `hT` step;
   (c) pointwise route: `BitVec.eq_of_getLsbD_eq` reduces to bits, but this is slower, not faster —
       use only if (a),(b) both fail.

## 4. Supporting Evidence & Positive Test Cases

`scratch/check_sep6.py` parses `obsTable11` and `sep6Obs11` directly out of
`nodes/decorationObs_1_1_props/proof_scaffold.lean` (so the data checked is the data the kernel
sees), implements `orMaskList11` with the exact Lean semantics (rows whose predicate holds are OR'ed,
`f = id`, start value `0`), and checks all 4096 pairs:

```
pairs 4096 nonzero sep6 masks 2815 failures 0 []
i=0,p=6: m6 = 0x683842ecc1def541 m64 = 0xffffffffffffffff
```

Hand-check of the instance `i=0, p=6`: only `sep6Obs11[0] = 0x683842ecc1def541` has bits 0 and 6
set among the 6 sep rows (`…41` = `0100 0001`), so `m6 = 0x683842ecc1def541`; the table rows with
bits 0 and 6 set OR to all ones, so `m6 &&& ~~~m64 = 0`. Independent confirmation: the parent's
Revision-1 findings report "triple_and_sep6 (m6 &&& ~~~m64 = 0): 4096 passes" from a separate
script (`verify_props11.py`).

## 5. Adversarial Refutation & Falsification Attempts

- Diagonal `i = p`: included in the 4096 (the statement quantifies over all pairs, no `i ≠ p`);
  all pass.
- Pairs with no qualifying sep row (1281 of 4096): `m6 = 0`, the AND is trivially `0`. Pass.
- Pairs with no qualifying table row would give `m64 = 0`, `~~~m64 = allOnes`, requiring `m6 = 0`;
  the script found no failing pair, so whenever a sep row qualifies some table row also does.
- Data drift: the script reads the tables from the parent scaffold file rather than a copy, so a
  stale literal cannot hide a failure.
- `~~~` on `BitVec 64` is the 64-bit complement (`getLsbD_not` has the `decide (i < 64)` guard,
  confirmed by `#check`), matching Python's `~m & (2^64-1)`.

No counterexample.

## 6. Freshness & Anti-Recycling Audit

No `[LEMMA]` steps, so nothing is recycled and no sibling is cited. §6 of the context lists no
retired decompositions. Siblings `obsTable11_cert_triple_not_imp_hi`, `obsTable11_cert_triple_and_xor`
are independent certificates and are not used.

## 7. Open Risks

- Kernel time/heartbeats in the verifier (the only risk). Measured ~77 s for three certificates as
  standalone declarations; fallbacks (a)-(b) in s1 address it. The statement itself is true
  (4096/4096 in §4).
