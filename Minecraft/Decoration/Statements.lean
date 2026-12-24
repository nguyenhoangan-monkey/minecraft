module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.FiberParityObstruction
import Minecraft.Decoration.High59Lift
import Minecraft.Decoration.Naive
public import Minecraft.Decoration.OddOddBits
public import Minecraft.Decoration.Reduction10

/- black box proof -/
public theorem decoration_seed_2adic_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 2 ((2 : ℝ) ^ (59 : ℕ)) := by
  intro chunkX chunkZ
  exact ⟨fun N decode => ConcreteUFast u64 2 N 64 decode, rfl, 2 ^ 59, by positivity,
    by norm_num, decorationInversion chunkX chunkZ, decorationCandidate_concreteUFast chunkX chunkZ⟩

public theorem decoration_seed_minus_1_proof :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ chunkX chunkZ : u64,
        DecorationSeedTheorem chunkX chunkZ 317 ((2 : ℝ) ^ ((59 : ℝ) - ε)) := by
  obtain ⟨ε, hε, hN⟩ :=
    exists_eps_of_lt_rpow (x := ((2 ^ 59 - 1 : ℕ) : ℝ)) (t := 59) (by norm_num) (by norm_num)
  refine ⟨ε, hε, fun chunkX chunkZ => ?_⟩
  exact ⟨fun N d => ConcreteUFast u64 317 N 64 d, rfl, 2 ^ 59 - 1, by norm_num, hN.le,
    decorationAlmostInversion chunkX chunkZ,
    decorationAlmostInversion_concreteUFast chunkX chunkZ⟩

/- why white box proof is so fucking hard -/
public theorem decoration_seed_of_high59_unranker_proof (chunkX chunkZ : u64) {budget maxGates : Nat}
    (hfit : budget + (if ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 then 2 else 0) ≤
      maxGates)
    (hunrank : High59Unranker chunkX chunkZ budget) :
    DecorationSeedTheorem chunkX chunkZ maxGates ((2 : ℝ) ^ (58 : ℕ)) := by
  exact decoration_seed_of_high59_unranker chunkX chunkZ hfit hunrank

public theorem high59Unranker_iff_mem_attainableImage_proof (chunkX chunkZ : u64) (budget : Nat) :
    High59Unranker chunkX chunkZ budget ↔
      ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
        0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
        cHigh.program.cost affineLUTCost ≤ budget ∧
        ∀ world : u64,
          world.extractLsb' 5 59 ∈ attainableImage rs cHigh (decorationSeed world chunkX chunkZ) := by
  exact high59Unranker_iff_mem_attainableImage chunkX chunkZ budget

public theorem decoration_seed_even_even_proof :
    ∀ chunkX chunkZ : u64,
      2 ∣ chunkX.toNat → 2 ∣ chunkZ.toNat →
        DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) :=
  fun chunkX chunkZ => decoration_seed_even_even chunkX chunkZ

/- (1, 0) reduction: the high 59 bits are the observation XOR the multiplier bits -/

public theorem decorationSeed_1_0_algebra_proof :
    (∀ w : u64,
      decorationSeed w 1 0 = (16 : u64) * ((mixedParityNormMultipliers w).1) ^^^ w ∧
      w.extractLsb' 5 59 = (decorationSeed w 1 0).extractLsb' 5 59 ^^^ multAHi59 w) ∧
    (∀ {w₁ w₂ : u64},
      decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0 →
      w₁.extractLsb' 5 59 = w₂.extractLsb' 5 59 →
      w₁ = w₂) :=
  ⟨fun w => ⟨decorationSeed_1_0_norm w, high59_eq_obs_xor_multAHi59 w⟩,
    fun hD hhigh => eq_of_D_eq_of_high59_eq hD hhigh⟩

@[expose] public def MultAHi59Unranker (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cA : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cA.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      BitVec.ofFnLE (cA.eval affineLUTInterp
        (inputWires rs (decorationSeed world 1 0) g)) = multAHi59 world

public theorem high59Unranker_equiv_multAHi59_proof (budget : Nat) :
    (MultAHi59Unranker budget → High59Unranker 1 0 (budget + 59)) ∧
    (High59Unranker 1 0 budget → MultAHi59Unranker (budget + 59)) :=
  ⟨fun ⟨rs, cA, hpos, hN, hcost, hcA⟩ =>
      high59Unranker_of_multAHi59 (budget + 59) rs cA hpos hN
        (Nat.add_le_add_right hcost 59) hcA,
    multAHi59_of_high59Unranker budget⟩

/- (1, 0) obstruction: a single information-theoretic fact -/

public theorem fiber_parity_obstruction_1_0_proof (m : BitVec 59) (hm : m ≠ 0) :
    (∃ w₁ w₂ : u64,
      decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0 ∧
      gf2InnerProduct m (w₁.extractLsb' 5 59) ≠ gf2InnerProduct m (w₂.extractLsb' 5 59)) ∧
    (¬ ∃ f : u64 → Bool, ∀ w : u64,
      f (decorationSeed w 1 0) = gf2InnerProduct m (w.extractLsb' 5 59)) ∧
    (∀ (N : Nat) (F : u64 → Fin N → BitVec 59),
      (∀ w : u64, ∃ g : Fin N, F (decorationSeed w 1 0) g = w.extractLsb' 5 59) →
      ∃ o : u64, ∃ g₁ g₂ : Fin N,
        gf2InnerProduct m (F o g₁) ≠ gf2InnerProduct m (F o g₂)) := by
  refine ⟨?_, no_function_of_D_computes_parity m hm,
    fun N F hF => unranker_function_parity_must_vary N F hF m hm⟩
  obtain ⟨w₁, w₂, hD, _, hpar⟩ := exists_colliding_pair_diff_parity m hm
  exact ⟨w₁, w₂, hD, hpar⟩

/- (odd, odd) chunks: low bits only, not an observation-only invariant -/

public theorem odd_odd_low6_proof (world chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 ∧
    world.getLsbD 5 =
      ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^
        !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^
        oddOddRngBit1Parity world) :=
  ⟨odd_odd_low5 world chunkX chunkZ hx hz, odd_odd_bit5 world chunkX chunkZ hx hz⟩

/- holy grail -/
public theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
  sorry
