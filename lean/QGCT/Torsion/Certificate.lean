module

public import QGCT.Torsion.Rational

/-!
# Exact finite certificates for the isomorphism type
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

variable {t : ℝ} (h : |t| < 1)

theorem product_infinite : Infinite Product := by
  have he : |((1/12:ℚ) : ℝ)| < 1 := by norm_num
  have hi : Infinite (group U (R he)) := by
    rw [← not_finite_iff_infinite,finite_iff]
    norm_num
  obtain ⟨e⟩ := free he (outside (by norm_num) (by norm_num))
  exact Infinite.of_injective e.symm e.symm.injective

theorem faithful_infinite (hf : Function.Injective (presentation h)) :
    Infinite (group U (R h)) := by
  have := product_infinite
  rw [← presentation_range]
  exact Infinite.of_injective (MonoidHom.ofInjective hf) (MonoidHom.ofInjective hf).injective

def copy (X Y : GL₂) := Nonempty (Product ≃* group X Y)

theorem copy_infinite {X Y : GL₂} (he : copy X Y) : Infinite (group X Y) := by
  obtain ⟨e⟩ := he
  have := product_infinite
  exact Infinite.of_injective e e.injective

variable (z : ℕ → ℕ) (M d : ℕ)

def marker := R (inside z M d)

def Meets := ∃ j < M, d ≤ z j

theorem finite_certificate :
    Finite (group U (marker z M d)) ↔ ¬ Meets z M d := by
  rw [marker,finite_iff,Rat.cast_eq_zero,Meets,← nonzero,not_not]

theorem infinite_certificate :
    Infinite (group U (marker z M d)) ↔ Meets z M d := by
  rw [← not_finite_iff_infinite,finite_certificate,not_not]

theorem size_certificate :
    Nat.card (group U (marker z M d)) = 72 ↔ ¬ Meets z M d := by
  rw [marker,size_iff,Rat.cast_eq_zero,Meets,← nonzero,not_not]

theorem product_certificate :
    copy U (marker z M d) ↔ Meets z M d := by
  constructor
  · exact fun he => (infinite_certificate _ _ _).mp (copy_infinite he)
  intro hm
  exact free (inside _ _ _) (outside ((nonzero _ _ _).mpr hm) (interval _ _ _))

theorem kernel_certificate :
    Function.Injective (presentation (inside z M d)) ↔ Meets z M d := by
  constructor
  · exact fun he => (infinite_certificate z M d).mp (faithful_infinite _ he)
  intro hm
  exact faithful (inside _ _ _) (outside ((nonzero _ _ _).mpr hm) (interval _ _ _))

theorem classified :
    (amplitude z M d = 0 ∧ Finite (group U (marker z M d)) ∧
      Nat.card (group U (marker z M d)) = 72) ∨
    (amplitude z M d ≠ 0 ∧ Infinite (group U (marker z M d)) ∧
      copy U (marker z M d) ∧ Function.Injective (presentation (inside z M d))) := by
  rw [finite_certificate,size_certificate,infinite_certificate,product_certificate,
    kernel_certificate]
  by_cases he : Meets z M d
  · exact Or.inr ⟨(nonzero _ _ _).mpr he,he,he,he⟩
  exact Or.inl ⟨Classical.byContradiction fun h => he ((nonzero _ _ _).mp h),he,he⟩

end QGCT.Torsion
