module

public import Mathlib.Analysis.Fourier.ZMod
public import Minecraft.Reference

namespace Minecraft.Fourier

@[expose] public def toZMod {n : ℕ} (x : BitVec n) : ZMod (2 ^ n) :=
  (x.toNat : ZMod (2 ^ n))

@[expose] public def fromZMod {n : ℕ} (x : ZMod (2 ^ n)) : BitVec n :=
  BitVec.ofNat n x.val

public noncomputable def cycChar (n : ℕ) (γ x : ZMod (2 ^ n)) : ℂ :=
  ZMod.stdAddChar (γ * x)

public def walshSign {n : ℕ} (v x : BitVec n) : ℤ :=
  ∏ i : Fin n, if (v &&& x).getLsbD i.val then (-1 : ℤ) else 1

public noncomputable def walshCharR {n : ℕ} (v x : BitVec n) : ℝ :=
  (walshSign v x : ℝ)

public noncomputable def walshChar {n : ℕ} (v x : BitVec n) : ℂ :=
  (walshSign v x : ℂ)

public def whtZ {n : ℕ} (g : BitVec n → ℤ) (u : BitVec n) : ℤ :=
  ∑ w : ZMod (2 ^ n), g (fromZMod w) * walshSign u (fromZMod w)

public noncomputable def whtR {n : ℕ} (g : BitVec n → ℝ) (u : BitVec n) : ℝ :=
  ((2 ^ n : ℝ)⁻¹) * ∑ w : ZMod (2 ^ n), g (fromZMod w) * walshCharR u (fromZMod w)

public noncomputable def fiberInd {n : ℕ} (f : BitVec n → BitVec n) (d w : BitVec n) : ℂ :=
  if f w = d then 1 else 0

public noncomputable def fiberSpec {n : ℕ} (f : BitVec n → BitVec n) (d : BitVec n)
    (α : ZMod (2 ^ n)) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    fiberInd f d (fromZMod w) * cycChar n (-α) w

public noncomputable def walshFiberIndR {n : ℕ} (f : BitVec n → BitVec n) (d w : BitVec n) : ℝ :=
  if f w = d then 1 else 0

public noncomputable def walshFiberSpecR {n : ℕ} (f : BitVec n → BitVec n) (d u : BitVec n) : ℝ :=
  whtR (walshFiberIndR f d) u

public noncomputable def ccCoeff {n : ℕ} (f : BitVec n → BitVec n) (γ α : ZMod (2 ^ n)) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    cycChar n γ (toZMod (f (fromZMod w))) * cycChar n (-α) w

public noncomputable def cwCoeff {n : ℕ} (f : BitVec n → BitVec n)
    (γ : ZMod (2 ^ n)) (u : BitVec n) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    cycChar n γ (toZMod (f (fromZMod w))) * walshChar u (fromZMod w)

public noncomputable def wcCoeff {n : ℕ} (f : BitVec n → BitVec n)
    (v : BitVec n) (α : ZMod (2 ^ n)) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    walshChar v (f (fromZMod w)) * cycChar n (-α) w

public noncomputable def wwCoeffR {n : ℕ} (f : BitVec n → BitVec n) (v u : BitVec n) : ℝ :=
  whtR (fun x => walshCharR v (f x)) u

public noncomputable def wwCoeff {n : ℕ} (f : BitVec n → BitVec n) (v u : BitVec n) : ℂ :=
  ((wwCoeffR f v u : ℝ) : ℂ)

public noncomputable def xorKernel (n : ℕ) (γ α₁ α₂ : ZMod (2 ^ n)) : ℂ :=
  (((2 ^ n : ℂ)⁻¹) ^ 2) * ∑ x : ZMod (2 ^ n), ∑ y : ZMod (2 ^ n),
    cycChar n γ (toZMod (fromZMod x ^^^ fromZMod y)) *
      cycChar n (-α₁) x * cycChar n (-α₂) y

public noncomputable def addKernelWWR (n : ℕ) (v u₁ u₂ : BitVec n) : ℝ :=
  (((2 ^ n : ℝ)⁻¹) ^ 2) * ∑ x : ZMod (2 ^ n), ∑ y : ZMod (2 ^ n),
    walshCharR v (fromZMod x + fromZMod y) *
      walshCharR u₁ (fromZMod x) * walshCharR u₂ (fromZMod y)

public noncomputable def outerCC (n : ℕ) (O : BitVec n × BitVec n → BitVec n)
    (α₁ η₀ ζ₀ : ZMod (2 ^ n)) : ℂ :=
  (((2 ^ n : ℂ)⁻¹) ^ 2) * ∑ lo : ZMod (2 ^ n), ∑ hi : ZMod (2 ^ n),
    cycChar n α₁ (toZMod (O (fromZMod lo, fromZMod hi))) *
      cycChar n (-η₀) lo * cycChar n (-ζ₀) hi

public noncomputable def outerCW (n : ℕ) (O : BitVec n × BitVec n → BitVec n)
    (α₁ : ZMod (2 ^ n)) (v₁ v₂ : BitVec n) : ℂ :=
  (((2 ^ n : ℂ)⁻¹) ^ 2) * ∑ lo : ZMod (2 ^ n), ∑ hi : ZMod (2 ^ n),
    cycChar n α₁ (toZMod (O (fromZMod lo, fromZMod hi))) *
      walshChar v₁ (fromZMod lo) * walshChar v₂ (fromZMod hi)

public noncomputable def outerWC (n : ℕ) (O : BitVec n × BitVec n → BitVec n)
    (v : BitVec n) (η₀ ζ₀ : ZMod (2 ^ n)) : ℂ :=
  (((2 ^ n : ℂ)⁻¹) ^ 2) * ∑ lo : ZMod (2 ^ n), ∑ hi : ZMod (2 ^ n),
    walshChar v (O (fromZMod lo, fromZMod hi)) *
      cycChar n (-η₀) lo * cycChar n (-ζ₀) hi

public noncomputable def outerWWR (n : ℕ) (O : BitVec n × BitVec n → BitVec n)
    (v v₁ v₂ : BitVec n) : ℝ :=
  (((2 ^ n : ℝ)⁻¹) ^ 2) * ∑ lo : ZMod (2 ^ n), ∑ hi : ZMod (2 ^ n),
    walshCharR v (O (fromZMod lo, fromZMod hi)) *
      walshCharR v₁ (fromZMod lo) * walshCharR v₂ (fromZMod hi)

public noncomputable def outerWW (n : ℕ) (O : BitVec n × BitVec n → BitVec n)
    (v v₁ v₂ : BitVec n) : ℂ :=
  ((outerWWR n O v v₁ v₂ : ℝ) : ℂ)

public noncomputable def innerCC (n : ℕ) (S : BitVec n → BitVec n × BitVec n)
    (η₀ ζ₀ δ : ZMod (2 ^ n)) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    cycChar n η₀ (toZMod (S (fromZMod w)).1) *
      cycChar n ζ₀ (toZMod (S (fromZMod w)).2) * cycChar n (-δ) w

public noncomputable def innerCW (n : ℕ) (S : BitVec n → BitVec n × BitVec n)
    (η₀ ζ₀ : ZMod (2 ^ n)) (u : BitVec n) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    cycChar n η₀ (toZMod (S (fromZMod w)).1) *
      cycChar n ζ₀ (toZMod (S (fromZMod w)).2) * walshChar u (fromZMod w)

public noncomputable def innerWC (n : ℕ) (S : BitVec n → BitVec n × BitVec n)
    (v₁ v₂ : BitVec n) (δ : ZMod (2 ^ n)) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : ZMod (2 ^ n),
    walshChar v₁ (S (fromZMod w)).1 *
      walshChar v₂ (S (fromZMod w)).2 * cycChar n (-δ) w

public noncomputable def innerWWR (n : ℕ) (S : BitVec n → BitVec n × BitVec n)
    (v₁ v₂ u : BitVec n) : ℝ :=
  whtR (fun x => walshCharR v₁ (S x).1 * walshCharR v₂ (S x).2) u

public noncomputable def innerWW (n : ℕ) (S : BitVec n → BitVec n × BitVec n)
    (v₁ v₂ u : BitVec n) : ℂ :=
  ((innerWWR n S v₁ v₂ u : ℝ) : ℂ)

@[expose] public def outerDecor (chunkX chunkZ : u64) (st : u64 × u64) : u64 :=
  let (a, b) := (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)
  ).run' st
  16 * chunkX * a + 16 * chunkZ * b

end Minecraft.Fourier
