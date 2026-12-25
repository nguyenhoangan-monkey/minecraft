# Findings: card56_final_count

## Revision 1 (informal plan)

- **Width.** `J` plus the three fresh digits `α0, α1, α2` gives `59 <= digitWidth rs`.
- **Capacity count (L1, `card56_capacity58_contra`).** A guess with 58 true digits contradicts
  `hsupp` and `prod <= 2^58` once `D >= 59`. `hsupp.1` forces exactly 58 true digits, and the strict
  half `hsupp.2` then gives `2^58 < prod`. This uses only arithmetic.
- **Obs cases A/B (L2, `card56_upper_seed_allTrue`).** `pair_pattern_hi` (with partner index `i0'`
  when the two obs indices coincide) gives an upper seed `allOnes ^^^ r` that clears both obs
  bits. Every bit `>= 5` of that seed is 1, so `J`, `α0` and the obs-carrying digit are all true.
- **Pure-seed case C (L3, `card56_pure_seed_contra`).**
  - `P g = (digits copying Sg, d_{α1}, d_{α2})` is surjective onto a type of size `2^58`, via an
    explicit `BitVec.ofFnLE` seed with `w_e := e2 ⊕ e1` when `α2 = w_e ⊕ w_b`. So `P` is bijective.
  - Two lower seeds with different `o_{i0}` collide under `P` but differ at `α0`.
  - L3 needs neither `hsupp` nor `J` nor distinctness of the `α`s.
- **Mathlib.** `Function.Surjective.injective_of_fintype` does not exist; use
  `Fintype.bijective_iff_surjective_and_card`. `Fintype.card_le_of_surjective` exists.
- **Checks.** `scratch/check.py` covered the capacity analog on 314 small `(rs, M)` pairs, the
  surjectivity witness and the seed facts, with 0 failures.

## Formal proof (proved directly, no subgoals)

- The three blueprint children (L1 capacity, L2 upper seed, L3 pure-seed pigeonhole) were small enough
  to be local `have`s (`capacity`, `upper`, and the Case C tail); no divergence in mathematics.
  The [CRUX] (L3) is discharged inline in the Case C section of `-- [START_PROOF]` (`hsurj`, `hinjP`,
  `hlow`, final collision).
- Lean notes: `Fintype.card ((Sg → Bool) × Bool × Bool) = 2^58` closes with
  `simp [Fintype.card_prod, Fintype.card_bool, hSgcard]`; `BitVec.ofFnLE` bits evaluate with
  `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte, Fin.eta]`.
