module

public import QGCT.Circle.Lift
public import QGCT.Circle.Exclusion

/-!
# A controlled conjugate of any cyclotomic spectrum
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Module IntermediateField

variable {n q : ℕ} {K L : Type*} [Field K] [Field L]

theorem norm_discriminant (τ : L →+* ℂ) (z : Fin n → L) :
    ‖τ ((vandermonde z).det ^ 2)‖ = delta (τ ∘ z) := by
  simp [delta_det,det_vandermonde,map_prod]

theorem integral_discriminant {z : Fin n → L} (hq : 0 < q) (hz : ∀ i, z i ^ q = 1) :
    IsIntegral ℤ ((vandermonde z).det ^ 2) := by
  have hi (i) : IsIntegral ℤ (z i) := IsIntegral.of_pow hq (by rw [hz]; exact isIntegral_one)
  rw [det_vandermonde]
  exact (IsIntegral.prod _ fun i _ => IsIntegral.prod _ fun j _ =>
    (hi j).sub (hi i)).pow _

theorem image_unit {z : Fin n → L} (hq : 0 < q) (hz : ∀ i, z i ^ q = 1)
    (τ : L →+* ℂ) (i : Fin n) : ‖(τ ∘ z) i‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (by rw [Function.comp_apply,← map_pow,hz,map_one]) hq.ne'

theorem selected [CharZero K] [CharZero L] [Algebra K L] [FiniteDimensional K L]
    [FiniteDimensional ℚ K] (σ : K →ₐ[ℚ] ℂ) {z : Fin n → L} (hn : 0 < n)
    (hq : 0 < q) (hz : ∀ i, z i ^ q = 1) (hi : Function.Injective z) :
    ∃ τ : L →+* ℂ, (∀ a : K, τ (algebraMap K L a) = σ a) ∧
      (∀ i, ‖(τ ∘ z) i‖ = 1) ∧ Spread (2 * finrank ℚ K) (τ ∘ z) := by
  let B := 2 * (n : ℝ)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast (by omega : 1 ≤ 2*n)
  have h (τ : L →+* ℂ) : ‖τ ((vandermonde z).det ^ 2)‖ ≤ B ^ (2*n) := by
    rw [norm_discriminant,mul_comm 2 n,pow_mul]
    have hd := disk (z := τ ∘ z) (fun i => (image_unit hq hz τ i).le)
    rw [Fintype.card_fin] at hd
    refine hd.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _) _)
    unfold B
    linarith
  obtain ⟨τ,hτ,hb⟩ := lift (integral_discriminant hq hz)
    (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hi)) σ (one_le_pow₀ hB) h
  rw [norm_discriminant,← pow_mul,mul_right_comm 2 n] at hb
  exact ⟨τ,hτ,image_unit hq hz τ,hb⟩

theorem embedded [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K] (σ : K →ₐ[ℚ] ℂ)
    {z : Fin n → ℂ} (hn : 0 < n) (hq : 0 < q) (hz : ∀ i, z i ^ q = 1)
    (hi : Function.Injective z) :
    ∃ (S : IntermediateField K ℂ) (τ : S →+* ℂ) (w : Fin n → S),
      (∀ a : K, τ (algebraMap K S a) = σ a) ∧ (∀ i, (w i : ℂ) = z i) ∧
      (∀ i, ‖(τ ∘ w) i‖ = 1) ∧ Spread (2 * finrank ℚ K) (τ ∘ w) := by
  let S := IntermediateField.adjoin K (Set.range z)
  have : Finite (Set.range z) := (Set.finite_range z).to_subtype
  have : FiniteDimensional K S := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact IsIntegral.of_pow hq (by rw [hz]; exact isIntegral_one))
  let w : Fin n → S := fun i => ⟨z i,subset_adjoin K _ (Set.mem_range_self i)⟩
  have hw (i) : w i ^ q = 1 := Subtype.ext (hz i)
  have hwi : Function.Injective w := fun _ _ e => hi (congrArg Subtype.val e)
  obtain ⟨τ,hτ,hu,hd⟩ := selected σ hn hq hw hwi
  exact ⟨S,τ,w,hτ,fun _ => rfl,hu,hd⟩

end QGCT.Circle
