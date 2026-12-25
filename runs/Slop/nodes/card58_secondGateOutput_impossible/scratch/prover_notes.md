# Prover notes: card58_secondGateOutput_impossible

Idea: semantic evaluation of the circuit at chosen guesses `g w`, then a finite case table on the
shapes of gates 0 and 1, each leaf killed by evaluating at a named word (`twoPow 64 a`, or
`ofNat 64 r` with `r < 16`) or by an obs lemma (AND / PAIR). This is blueprint s5/s6, done inline.

1. Output `k` evaluates to `w_k`. Inputs: obs input `castAdd i` = `o_i(w)`, guess input `natAdd j` = `U w j`.
2. `k` with guess-using output has `k >= 4`: else `k ∈ {0,1,2,3} = S_obs`, whose members do not use guess.
   So `a >= 4` (gate r1 is mixed).
3. Every `k ∈ S_guess` outputs a guess input wire (gate case: the gate would be in G_guess = ∅; input case: the
   single support index is >= 64). The map S_guess -> Fin D (k ↦ its index) is injective (outputs injective),
   and |S_guess| = D, so it is onto: every `j` has `U w j = w_m` with `m ∈ S_guess`, so `m >= 4` and
   `m ≠ a` (outputs a is a gate, outputs m an input).
   Consequences: `U (twoPow a) j = false`, `U (ofNat r) j = false` for r < 16.
4. Gate 0 (index 0) reads only inputs; mixed ⇒ one obs and one guess input: G0 = o_{i0} op0 U_{j0}.
   G0(twoPow a) = isXor0 && o_{i0}(..); G0(ofNat r) = isXor0 && o_{i0}(ofNat r).
5. Gate 1 reads inputs or gate 0 (only gate with index < 1); equals w_a. Descriptors d, d' ∈ {none, inl i, inr j}.
   Mixed ⇒ some descriptor is none-or-obs, and some is none-or-guess.
   AND: any inl i → hAnd. inr in either slot → at twoPow a RHS false, LHS true. (none,none): isXor0=false at
     twoPow a RHS false; isXor0=true, at ofNat r (hB0 i0) LHS false, RHS o_{i0}=true.
   XOR: (none,none) RHS false, LHS true at twoPow a. (inl,inl) no guess; (inr,inr) no obs.
     (inl i, inr j) or swap: at ofNat r (hB0 i): false = true ^^ false.
     (none, inr j) or swap: isXor0=false: twoPow a gives true = false ^^ false. isXor0 = true: ofNat r (hB0 i0):
       false = true ^^ false.
     (none, inl i') or swap: isXor0=false: ofNat r (hB0 i'): false = false ^^ true. isXor0=true:
       w_a = (o_{i0} ^^ w_{m0}) ^^ o_{i'} for all w ⇒ o_{i0} ^^ o_{i'} = w_a ^^ w_{m0}, m0 >= 4, m0 ≠ a: hPair.
All leaves closed.
