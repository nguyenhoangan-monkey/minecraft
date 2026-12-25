# Blueprint: card57_obs_eq_highBits
Revision: 1

## 1. Statement
Let `obs : u64 → u64` satisfy `DecObsProps obs`. Write $o_i(w)$ := `(obs w).getLsbD i` and
$w_k$ := `w.getLsbD k`.
1. For every `i p : Fin 64` with `4 ≤ p`, it is not the case that $o_i(w) = w_p$ for all `w`.
2. For every `i p q : Fin 64` with `4 ≤ p`, `4 ≤ q`, `p ≠ q`, it is not the case that
   $o_i(w) = w_p \oplus w_q$ for all `w`.

Exactly the formal signature, no change:
```lean
theorem card57_obs_eq_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    (∀ (i p : Fin 64), 4 ≤ p.val →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val) ∧
    (∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
```

Calibration: a one-witness exercise, the same size as the proved-shape sibling
`card57_obs_and_highBit`. Both identities force $o_i \equiv 0$ on the 16 states
`BitVec.ofNat 64 r` ($r<16$), because every bit at position $\ge 4$ of such a state is $0$; the field
`DecObsProps.not_zero_B0_16` says exactly that $o_i$ is not identically $0$ there. Zero separable
claims: **no children**, all steps `[ELEM]`/`[CITE]`.

## 2. Strategy
Restrict to the family $B_0[{:}16] = \{\texttt{BitVec.ofNat 64 r} : r < 16\}$. Since $r < 16 = 2^4 \le 2^k$
for every $k \ge 4$, bit $k$ of `ofNat r` is $0$ (fact BF2). So on this family the right-hand sides
$w_p$ and $w_p \oplus w_q$ are both `false`, while `hobs.not_zero_B0_16 i` provides an $r<16$ with
$o_i(\texttt{ofNat } r) = $ `true`. Specializing the hypothesised identity at that state gives
`true = false`.

Divergence from the parent sketch (`nodes/mixed_regime_card57_impossible/scratch/blueprint.md`, step
[s2]): the parent split off `p = 4` / `q = 4` and used `ne_w4_B0` there. That split is unnecessary —
BF2 holds for `k = 4` already ($r < 16 = 2^4$), so one uniform argument with `not_zero_B0_16` covers
every case. The parent's route is also correct; this one is shorter. The hypothesis `p ≠ q` is not
used (the claim holds even for `p = q`, where the right side is `false`).

## 3. Proof

Bit fact used twice:

**(BF2)** For `r : Fin 16` and `k : ℕ` with `4 ≤ k`: `(BitVec.ofNat 64 r.val).getLsbD k = false`.

Proof. `BitVec.getLsbD_ofNat 64 r.val k : (BitVec.ofNat 64 r.val).getLsbD k = (decide (k < 64) && r.val.testBit k)`.
Now `r.val < 16 = 2^4 ≤ 2^k` (`r.isLt`, then `Nat.pow_le_pow_right (by norm_num : 2 > 0) hk : 2^4 ≤ 2^k`),
so `Nat.testBit_lt_two_pow : r.val < 2^k → r.val.testBit k = false` gives the second conjunct `false`,
and `b && false = false`. Lean shape:
```lean
have bf2 : ∀ (r : Fin 16) (k : ℕ), 4 ≤ k → (BitVec.ofNat 64 r.val).getLsbD k = false := by
  intro r k hk
  have hlt : r.val < 2 ^ k :=
    lt_of_lt_of_le r.isLt (by simpa using Nat.pow_le_pow_right (by norm_num : 2 > 0) hk)
  simp [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hlt]
```
(Fallback for `hlt`: `calc r.val < 16 := r.isLt; _ = 2^4 := by norm_num; _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk`.)
Make `bf2` a `have` at the top of the proof (or a private helper lemma) since both parts use it.

1. [s1] [ELEM] `refine ⟨?_, ?_⟩`, and prove `bf2` as above.

2. [s2] [CITE] DecObsProps.not_zero_B0_16 : `DecObsProps obs → ∀ (i : Fin 64), ∃ r : Fin 16, (obs (BitVec.ofNat 64 ↑r)).getLsbD ↑i = true`.

   Structure field of `hobs`; `#check`-confirmed with exactly this shape. Used in s3 and s4 as
   `obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i`.

3. [s3] [ELEM] Part 1. `intro i p hp h` with `h : ∀ w, (obs w).getLsbD i.val = w.getLsbD p.val`.
   `obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i`. Then
   `have h1 := h (BitVec.ofNat 64 r.val)` : `(obs (ofNat r)).getLsbD i = (ofNat r).getLsbD p`.
   Rewrite the RHS by `bf2 r p.val hp` (`= false`) and the LHS by `hr` (`= true`): `true = false`.
   Close: `rw [hr, bf2 r p.val hp] at h1; exact Bool.noConfusion h1` (or `simp at h1`, or
   `exact absurd h1 (by decide)`).

4. [s4] [ELEM] Part 2. `intro i p q hp hq _hpq h` with
   `h : ∀ w, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val)`.
   `obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i`;
   `have h2 := h (BitVec.ofNat 64 r.val)`;
   `rw [hr, bf2 r p.val hp, bf2 r q.val hq] at h2` gives `h2 : true = (false ^^ false)`;
   `Bool.false_xor`/`decide` reduces the RHS to `false`, so `simp at h2` closes.

Note on syntactic matching: `hr` is stated about `obs (BitVec.ofNat 64 ↑r)` where `↑r = r.val`
(`Fin.val` coercion), which is the same term as in `h (BitVec.ofNat 64 r.val)`, so `rw [hr] at h1`
fires directly.

## 4. Supporting Evidence & Positive Test Cases
- `scratch/test_cases.py`:
  - BF2: for all $r \in [0,16)$, $k \in [4,64)$, bit $k$ of $r$ is $0$ — 0 failures out of 960.
  - On the real observation table (`obsTable` in `Minecraft/Slop.lean`, which is
    `decorationObs 1 0` at `seed64 r`; for $r<16$, `seed64 r = ofNat r`): `not_zero_B0_16` holds for
    all 64 bits (no violations), and **no** pair $(i,p)$ with $p \ge 4$ and **no** triple $(i,p,q)$
    with $p\ne q \ge 4$ satisfies the identity even when restricted to $r<16$ (0 and 0 survivors).
- Worked instance: $r = 13 = 0b1101$; `ofNat 64 13` has bits $0..3 = 1,0,1,1$ and bits $4..63 = 0$.
  So $w_4 = w_{17} = 0$ and $w_4 \oplus w_{17} = 0$; if $o_i(\texttt{ofNat }13) = 1$ the identity fails at this state.
- `#check` probe (`scratch/probe.lean`, against `Minecraft.Slop`) confirmed shapes:
  `DecObsProps.not_zero_B0_16`, `BitVec.getLsbD_ofNat : (BitVec.ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`,
  `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false`,
  `Nat.pow_le_pow_right : n > 0 → i ≤ j → n ^ i ≤ n ^ j`, `Bool.false_xor`, `Bool.xor_false`,
  `Bool.false_ne_true`. (Sibling finding: `Nat.testBit_eq_false_of_lt` does NOT exist.)

## 5. Adversarial Refutation & Falsification Attempts
- **Is `4 ≤ p` needed?** Yes: for $p<4$, `low_lt4` gives $o_p(w) = w_p$ for all $w$, so Part 1 with
  $i = p$ is a true identity; in the proof, BF2 fails at $k = 3$ (bit 3 of $r$ is 1 for $r = 8..15$,
  printed by the script). Similarly Part 2 fails to be provable this way if $p<4$.
- **Boundary `p = 4`.** $2^4 = 16 > r$ for all $r<16$, so BF2 holds; no special case (unlike the parent's
  sketch, which used `ne_w4_B0`). Cross-check with `low_eq4`: $o_4 = \lnot w_4$, so $o_4 = w_4$ is false
  as expected — consistent.
- **Boundary `p = 63`.** `decide (63 < 64) = true`, and $r < 16 < 2^{63}$; BF2 holds.
- **`p = q`** (excluded by hypothesis, but probed): RHS is $w_p \oplus w_p = 0$ for every $w$, and
  the claim "no $o_i \equiv 0$" still follows from `not_zero_B0_16`; so the argument never needs
  `p ≠ q`. No hidden reliance.
- **`i` arbitrary (including $i < 4$, $i = 4$).** `not_zero_B0_16` is quantified over all `i : Fin 64`. For $i<4$ the
  field picks some $r$ with bit $i$ set; for $i = 4$, $o_4(\texttt{ofNat } r) = \lnot 0 = 1$ for every $r<16$.
- **Could a `DecObsProps` obs satisfy the identity?** No: the identity forces $o_i(\texttt{ofNat } r) = 0$
  for all 16 values $r<16$, directly negating `not_zero_B0_16 i`. The argument uses only that field.

## 6. Freshness & Anti-Recycling Audit
No `[LEMMA]` steps; no children. Context §6 lists no retired decompositions and §5 no prior attempts.
No unproved sibling (`card57_obs_and_highBit`, `card57_obs_pair_highBits`, ...) is cited. The only cited
facts are a structure field of `hobs` and core `BitVec`/`Nat`/`Bool` lemmas confirmed by `#check`.

## 7. Open Risks
- Only formalization friction in BF2: whether `Nat.pow_le_pow_right` returns `2^4 ≤ 2^k` in a form
  `simpa` turns into `16 ≤ 2^k`; the `calc` fallback in §3 avoids that. If `simp [BitVec.getLsbD_ofNat, ...]`
  leaves `decide (k < 64) && false`, `Bool.and_false` closes it.
- Nothing mathematical is open.
