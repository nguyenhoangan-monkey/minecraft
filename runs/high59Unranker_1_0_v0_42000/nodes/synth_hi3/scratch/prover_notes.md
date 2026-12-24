# Prover notes: synth_hi3 (attempt 2)

Idea: representation change. The sum `(x0 ^^^ v0World δ) + kGolden` is re-expressed through
fields of one shared 59-bit sum `S` (carry identity), which lets the first `kMix1` product be
shared across δ = 1,2,3. Full closed informal proof: blueprint Section 3 (h1.a, h1.b worked
numerically; h2 range split; s9/s10 Nat arithmetic; e6 chain).

## CRUX h1 in toNat (closed)
G = kGolden = 39·2^58 + gMid·2^30 + 3·2^28 + gL, gMid = 148760293, gL = 256539669.
y := x0 ^^^ v0World δ = H6 ++ (M ++ (δ ++ L)) by bit split (uses x0[28]=x0[29]=0).
S = m·2^30 + 2^28 + l + (gMid·2^30 + 3·2^28 + gL) = (m+gMid+1)·2^30 + T, T = l + gL < 2^29.
LHS = (h·2^58 + m·2^30 + d·2^28 + l + G) mod 2^64
    = ((h+39)·2^58 + (m+gMid+1)·2^30 + (d-1+c0)·2^28 + T mod 2^28) mod 2^64, c0 = T/2^28, d ≥ 1.
(m+gMid+1)·2^30 = S58·2^58 + S[30..57]·2^30, so LHS = ((h+39+S58) mod 64)·2^58 + S[30..57]·2^30
  + (c0+d-1)·2^28 + S mod 2^28, and c0+d-1 ≤ 3, which is RHS.toNat.
All of it is linear with div/mod by numerals: omega after toNat normalisation, per d ∈ {1,2,3}.

## mixTail (h3), inline
C = B ^^^ (B >>> 27): synth_xorWord (64); D = C * kMix2: synth_mulConst kMix2 row (3449);
D ^^^ (D >>> 31): synth_xorWord (64). Bits of W >>> k are bits of W or constant false.
