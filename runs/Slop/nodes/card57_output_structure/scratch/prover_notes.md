# Prover notes: card57_output_structure

Idea: pigeonhole (injection between equal-size finite sets is onto) + image cardinality.

(A) input wire `input ι` has support {ι}; obs-use iff ι<64, guess-use iff 64≤ι; never both.
(B) If wireUsesGuess (outputs k) then k ∉ S_obs = {0,1,2,3}, so 4 ≤ k.

Part 1: every k ∈ S_mix has outputs k = gate r (by A, cases on the wire). Let
T = S_mix.image outputs, Gs = univ.image gate. T ⊆ Gs, |T| = |S_mix| = 3 (injective),
|Gs| = c.size = 3. So T = Gs (eq_of_subset_of_card_le). For r, gate r ∈ Gs = T gives x ∈ S_mix
with outputs x = gate r; x mixed gives the two support facts (rewrite), and 4 ≤ x by (B).

Part 2: j ∈ guessInIndices gives m with outputs m = input (natAdd 64 j); this wire uses guess
(support {natAdd 64 j}, value 64+j ≥ 64); (B) gives 4 ≤ m.

Part 3: every k ∈ S_guess has outputs k = input (natAdd 64 j): the wire uses guess not obs; if
gate r then r ∈ G_guess = ∅, contradiction; if input ι then 64 ≤ ι, j = ι-64.
S_guess.image outputs ⊆ guessInIndices.image φ, φ j = input (natAdd 64 j). Cards:
57 = |S_guess| = |image| ≤ |guessInIndices.image φ| ≤ |guessInIndices|.
