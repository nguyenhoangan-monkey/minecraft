# Prover notes: synth_matchBit

Idea: representation change — `multHi59` is a straight-line circuit of word operations; the gate
cost is the sum of the word gadgets; re-indexing operations (rotl, <<<, extractLsb', ++, padded
bit) create no gates because every output bit *is* an available bit or a constant.

Words (opaque names, each fixed by an equation `hW : W = fun x => ...`):
S1 = LO+HI; R1 = rotl S1 17 + LO; H = HI ^^^ LO; E = rotl LO 49 ^^^ H; L2 = E ^^^ (H <<< 21);
S2 = L2 + rotl H 28; R2 = rotl S2 17 + L2;
HA = R1[32..60) - zeroExt28(R2[63]).
Then multHi59 (LO x) (HI x) = HA x ++ R2[33..64) definitionally (unfold lets, xoroOut).

Free inclusions (bit index arithmetic):
- rotl v r (r ≤ 64), bit i<64 = (i ≥ r ∧ v[i-r]) ∨ v[64-r+i]; if i<r the left is false, the
  bit is v[64-r+i] with 64-r+i<64; if i ≥ r then 64-r+i ≥ 64 so right is false, bit is v[i-r].
- v <<< k, bit i = (i ≥ k) ∧ v[i-k]: constant false if i<k, else v[i-k].
- extractLsb' s l, bit i<l = v[s+i], s+i < w when s+l ≤ w.
- A ++ B, bit i<p+q = if i<q then B[i] else A[i-q].
- (ofBool b).setWidth w, bit i = (i = 0) ∧ b: b if i = 0, constant false otherwise.

Costs: adder 5w (synth_adc with cin = const false; ofBool false = 0, + 0 = id),
xor w, sub 6w, eq 3w. Total 320+320+64+64+64+320+320+168+177 = 1817 ≤ 2150.

Composition: `step` (Synthesis.comp + mono) keeps all earlier targets available, so each
stage's sources need only be ⊆ s0 ∪ (earlier targets), which follows from the free inclusions.
Gadgets synth_adc, synth_subWord, synth_eqWord are separate generic results (blueprint
[LEMMA]s) — declared as subgoals; synth_xorWord is proved (§10).
