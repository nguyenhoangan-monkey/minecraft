# Prover notes: card58_regimeA_impossible

Idea: look at the unique mixed gate rm (extremal/unique object) and evaluate at one test word.

Notation: g w := choice from hinv w; V u w := trace gf2Interp (inputWires rs (obs w) (g w)) u; Sup u := wireSupport u.

1. hout: V (outputs k) w = w_k (bit k of ofFnLE equation). hobsIn: V (input i) w = o_i(w) for i < 64.
2. G_mix={rm}, G_obs={ro}, S_mix={b}, G_guess=∅.
   - guess-using gate r => r = rm (else r in G_guess=∅).  obs-using non-guess gate r => r = ro.
3. outputs b = gate rm (input wire cannot use both kinds, support singleton); b ∉ S_obs (b uses guess) so b>=5.
4. output 4 ∈ S_obs: if input idx then idx<64 and o_idx = w_4 for all w, contradicting ne_w4_B0.
   So outputs 4 = gate r, r obs-only => r = ro, V(gate ro) w = w_4.
5. Coverage: T := S_guess.image outputs has card D (hinj); T ⊆ U := univ.image (j ↦ input(natAdd 64 j)), |U| ≤ D.
   (m ∈ S_guess: outputs m is not a gate [would be in G_guess=∅], so input idx with idx>=64.) Hence T = U.
6. Ordering: for every program p, a gate j occurring among the wires of line r satisfies j<r.
   Induction on p, Fin.lastCases on r, lines_gate_last / lines_gate_castSucc, mapWires_wires, castSucc.
7. lines_eval (defeq): V(gate rm) = gf2Interp op (V ∘ wires), Sup(gate rm) = univ.biUnion (Sup ∘ wires).
   op = const: Sup = ∅, contradicts rm obs-using.
   op ∈ {xor, and}: wires 0, wires 1 are earlier than rm.
8. Classification of a wire u earlier than rm:
   (A) u = guess input natAdd j: Sup has no obs index; by coverage u = outputs m, m ∈ S_guess so m>=5 (m ∉ S_obs),
       m ≠ b (outputs b is a gate); V u w = w_m.
   (B) u has no guess index (obs input: V = o_i; earlier gate: not guess-using since ≠ rm) and if it uses obs,
       V u = o_i or V u = w_4 (gate case: obs-only gate = ro).
   Both wires (A): rm has no obs index. Both (B): no guess index. So one A, other B using obs.
9. Close: w_b = w_m op Y (or Y op w_m, commute).
   and: at twoPow b, w_b=1, w_m=0.  xor with w_4: at twoPow b, 1 = 0^^0 (b>=5).
   xor with o_i: not_zero_B0_16 i gives r<16 with o_i(ofNat r)=1; bits b,m>=4 of ofNat r are 0: 0 = 0^^1.
