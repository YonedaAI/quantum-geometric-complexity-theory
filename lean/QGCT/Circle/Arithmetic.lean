module

public import QGCT.Circle.Embedded

/-!
# Arithmetic exclusion for finite cyclic spectra

At sufficiently long truncations a polynomial with distinct roots of
unity cannot have a prefix vanishing at the reciprocal of a fixed
nonzero algebraic integer inside the unit disk. Orders are arbitrary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Module IntermediateField Filter

theorem transfer_prefix {K : Type*} [Field K] [Algebra K ℂ] {n L : ℕ} (a : K)
    (S : IntermediateField K ℂ) (τ : S →+* ℂ) (w : Fin n → S) {z : Fin n → ℂ}
    (hw : ∀ i, (w i : ℂ) = z i)
    (he : prefixValue z L (algebraMap K ℂ a)⁻¹ = 0) :
    prefixValue (τ ∘ w) L (τ (algebraMap K S a))⁻¹ = 0 := by
  have hh : prefixValue w L (algebraMap K S a)⁻¹ = 0 := by
    apply (algebraMap S ℂ).injective
    have hs : algebraMap S ℂ ∘ w = z := funext hw
    rw [map_prefix,hs,map_inv₀,← IsScalarTower.algebraMap_apply,map_zero]
    exact he
  rw [← map_inv₀,← map_prefix,hh,map_zero]

theorem cyclotomic {a : ℂ} (ha : IsIntegral ℤ a) (ha0 : a ≠ 0) (hr : ‖a‖ < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ n, 0 < n → n ≤ 3*L → ∀ z : Fin n → ℂ, Function.Injective z →
      ∀ q : ℕ, 0 < q → (∀ i, z i ^ q = 1) → prefixValue z L a⁻¹ ≠ 0 := by
  let K := ℚ⟮a⟯
  let α : K := AdjoinSimple.gen ℚ a
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha.tower_top
  have hi : IsIntegral ℤ α := (isIntegral_algebraMap_iff (B := ℂ)).mp ha
  have he : α ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨σ,hσ⟩ := expanding hi he K.val hr
  have hw : (σ α)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp (zero_lt_one.trans hσ).ne')
  have h1 : ‖(σ α)⁻¹‖ < 1 := by
    rw [norm_inv,inv_lt_one₀ (zero_lt_one.trans hσ)]
    exact hσ
  filter_upwards [no_prefix (2*finrank ℚ K) hw h1] with L hL
  intro n hn hnl z hzi q hq hz hp
  obtain ⟨S,τ,w,hτ,hw',hu,hd⟩ := embedded σ hn hq hz hzi
  have hh := transfer_prefix α S τ w hw' hp
  rw [hτ] at hh
  exact hL n hnl _ hu hd hh

end QGCT.Circle
