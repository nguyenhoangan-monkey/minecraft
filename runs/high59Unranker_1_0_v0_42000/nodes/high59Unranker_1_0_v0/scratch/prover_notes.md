# Prover notes: high59Unranker_1_0_v0

Idea: **representation change** (semantic unranker statement -> word-level synthesis bound for
an explicit, sharing-friendly function), then distributed circuit construction. The blueprint
(rev 1) is the plan of record; these notes fix what the root itself proves and what it hands
down.

## Root argument (closed, given the children)

1. `high59Unranker_of_twoOfFour` (public) reduces the goal to: a `LUTCircuit nIn 59` `c` with
   `cost ≤ 42000` and `∀ o g, ofFnLE (c.eval affineLUTInterp (inputWires .. o g)) =
   twoOfFour o (guessCoset g) (guessSel g)`. `NoV0Triple` is passed through.
2. Synthesis bound `Synthesis gf2Interp (inputs nIn) (wordBits F) 42000` with
   `F x = fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)`. `wordBits F = Set.range f`,
   `f j x = (F x).getLsbD j`, so `Synthesis.exists_circuit_outputs` gives a `Gf2Circuit d`
   with `d.eval gf2Interp x = fun j => (F x).getLsbD j` and `d.size ≤ 42000`.
3. GF(2) -> LUT bridge (s1): structural map of programs, `.gate p ⟨op, ws⟩ ↦
   .gate (map p) ⟨.gate op, ws⟩`. By induction `eval` agrees (both sides run `gf2Interp op`
   on the same wires; `Program.eval.eq_2`), and cost is exactly `g` (`Program.cost_gate`,
   `affineLUTCost (.gate _) = 1`). **Checked in Lean (probe3.lean).**
4. Spec: `ofFnLE (fun j => (F x).getLsbD j) = F x` (`eq_of_getLsbD_eq`, `getLsbD_ofFnLE`).
   Decoders (s2): with `x = inputWires .. o g`, `obsOf x = o` (`inputWires_castAdd`, RawBits
   instance is `id`), `cosetOf x = guessCoset g` (`inputWires_guessCoset` at `Fin.cast _ i`,
   value `↑i`), `selOf x = guessSel g` (`inputWires_guessSel`).
5. `fastTwoOfFour o c t = twoOfFour o c t` (s3):
   (a) `pick p t = pick3 (p 1) (p 2) (p 3) t`: `pick` filters the literal list `[1,2,3]`, and
       the `if`-chain in `pick3` agrees with `p` on `1, 2, 3` (`decide` on BitVec 2 literals).
   (b) consistency identity: `consistent o x = (multHi59 (mix64 s) (mix64 (s + kGolden)) ==
       x ^^^ o.extractLsb' 5 59)`, `s = worldOf o x ^^^ kSilver`. `xSetSeed (worldOf o x) =
       (mix64 s, mix64 (s+kGolden))` by rfl; `decorationSeed w 1 0 = 16 * A ^^^ w`,
       `A = (nextLongJ.run (xSetSeed w)).1 ||| 1`; `nextLongJ.run (lo,hi)` unfolds to
       `signExtend(hi32) <<< 32 + signExtend(lo32)` with `hi32` from `xoroOut lo hi` and `lo32`
       from `xoroOut lo' hi'`. Then two multiplication-free `bv_decide` identities:
       (iv) bits 1..59 of `(that ||| 1)` are `multHi59`'s formula in `r1, r2`;
       (v) `((B ||| 1) <<< 4 ^^^ worldOf o x == o) = ((B ||| 1).extractLsb' 1 59 ==
       x ^^^ o.extractLsb' 5 59)`: the low 5 bits always agree (`(16A)[0..3]=0`, `(16A)[4]=1`,
       `worldOf` low bits are `o[0..4] ^^^ 16`), the high 59 bits of the world are `x`.
   (c) `worldOf o (candidate c δ) ^^^ kSilver = x0Of o c ^^^ v0World δ` from
       `worldOf_candidate` + xor assoc/comm, so `consistent o (candidate c δ) = matchBit o c δ`.

## Assembly (s16) — closed given s4, s5, s12, s13, s14, s15
For input `x`: `O = obsOf x`, `C = cosetOf x`, `t = selOf x`, `R = cosetRep C`.
`X0 = x0Of O C = worldOf O R ^^^ kSilver`. Every bit of `worldOf O R` is an input bit or a
constant (bits 0..4: `O[i] ^^ (i=4)`, but `^^ true` is not free!). So instead write
`X0 = rawW ^^^ (kSilver ^^^ 16)` where `rawW = (R.setWidth 64 <<< 5) ||| (O.setWidth 5).setWidth 64`
has bits that are input bits or constants: bits 0..4 are `O[i]`, bits 5..63 are `R[i-5]`,
and `R` bits are `C` bits or the constant `true` (positions 23, 24). One s5 call: 64 gates.
Then s12, s13 (hpin = `cosetRep_x0_pinned`), `TB = R ^^^ O.extractLsb' 5 59` (s4, 59),
`Tδ = TB ^^^ v0Target δ` (s5, 3×59), `Mδ = multHi59 LOδ HIδ == Tδ` (s14, 3×2150),
`out = candidate C (pick3 M1 M2 M3 t)` (s15, 80); constants 2 gates.
Total 2 + 64 + 12600 + 21900 + 59 + 177 + 6450 + 80 = 41332 ≤ 42000.
`Mδ = matchBit O C δ` because `Tδ = candidate C δ ^^^ O.extractLsb' 5 59` (xor assoc/comm) and
`LOδ, HIδ` are literally the `mix64` arguments in `matchBit`.
