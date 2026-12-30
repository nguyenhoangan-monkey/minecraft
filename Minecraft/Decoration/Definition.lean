module

public import Minecraft.Computability.Unranker
public import Minecraft.Reference

@[expose] public def decorationObs (chunkX chunkZ : u64) : u64 → u64 :=
  fun world => decorationSeed world chunkX chunkZ

@[expose] public def DecorationSeedTheoremFor (F : u64 → u64) (maxGates B : ℕ) : Prop :=
  ∃ N ≤ B, HaveToGuessXTimes F (CircuitDecoder u64 u64 maxGates) N

@[expose] public def DecorationSeedTheorem (chunkX chunkZ : u64) (maxGates B : ℕ) : Prop :=
  DecorationSeedTheoremFor (decorationObs chunkX chunkZ) maxGates B

@[expose] public def WorldBorder (x : u64) : Prop :=
  -1875000 ≤ x.toInt ∧ x.toInt < 1875000

@[expose] public def NotEvenChunkCoords (chunkX chunkZ : u64) : Prop :=
  chunkX.getLsbD 0 || chunkZ.getLsbD 0

@[expose] public def TwoAdicShell (F : u64 → u64) (parity : Bool) : Prop :=
  (∀ w : u64, ∀ i : Fin 4, (F w).getLsbD i.val = w.getLsbD i.val) ∧
  (∀ w : u64, (F w).getLsbD 4 = xor (w.getLsbD 4) parity)

@[expose] public def CircuitObstruction (F : u64 → u64) : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → a + b ≤ 5 →
    ∀ (ks : Fin a → Fin 64) (is : Fin b → Fin 64),
      (∀ j, 5 ≤ (ks j).val) → Function.Injective ks → Function.Injective is →
      ∀ (kv : Fin a → Bool) (iv : Fin b → Bool),
        ∃ w : u64,
          (∀ j, w.getLsbD (ks j).val = kv j) ∧
          (∀ j, (F w).getLsbD (is j).val = iv j)
