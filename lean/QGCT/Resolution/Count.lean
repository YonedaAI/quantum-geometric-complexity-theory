module

public import QGCT.Resolution.Isolation

/-!
# Counting modes in disjoint spectral windows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {A : Experiment E} {K : ℕ}

theorem distinct_arcs {t u v : Circle}
    (h : 8 ≤ (K:ℝ) * ‖(u:ℂ)-v‖)
    (hu : (K:ℝ) * ‖(t:ℂ)-u‖ < 4) (hv : (K:ℝ) * ‖(t:ℂ)-v‖ < 4) : False := by
  have he := norm_sub_le_norm_sub_add_norm_sub (u:ℂ) t v
  rw [norm_sub_rev _ (t:ℂ)] at he
  have hx := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  rw [mul_add] at hx
  linarith

theorem count [FiniteDimensional ℂ E] {I : Type*} [Fintype I] (z : I → Circle)
    (hs : ∀ i j, i ≠ j → 8 ≤ (K:ℝ) * ‖(z i:ℂ)-z j‖)
    (hh : ∀ i, Hits A K (z i)) : Fintype.card I ≤ finrank ℂ E := by
  unfold Hits at hh
  choose u hu hd using hh
  have hi : Function.Injective (fun i => (u i : ℂ)) := by
    intro i j he
    by_contra hn
    exact distinct_arcs (hs i j hn) (hd i) (by rw [show u i = u j from Circle.coe_inj.mp he]; exact hd j)
  unfold Occurs at hu
  choose v hv he using hu
  let T : End ℂ E := (motion A).toLinearMap
  have he' (i : I) : T.HasEigenvector (u i : ℂ) (v i) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (he i),hv i⟩
  exact (T.eigenvectors_linearIndependent' _ hi _ he').fintype_card_le_finrank

end QGCT.Resolution
