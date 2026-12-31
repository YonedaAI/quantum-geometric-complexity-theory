module

public import QGCT.Quadrature.Formula

/-!
# All subset products are necessary and sufficient
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

variable [Fintype I]

omit [Fintype I] in
theorem restrict (W : Finset I) (m p : Finset I → ℂ)
    (h : ∀ A ⊆ W, m A = p A) {L : List I} (hl : L.toFinset ⊆ W) :
    expression W m L = expression W p L := by
  have he : tails m L = tails p L := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.toFinset_cons,insert_subset_iff] at hl
      rw [tails,tails,h _ hl.2,ih hl.2]
  unfold expression
  exact congrArg₂ (· + ·) he (sum_congr rfl fun i hi => h _ (insert_subset (mem_sdiff.mp hi).1 hl))

theorem optimal {W : Finset I} (hw : W.Nonempty) (c : Finset I → ℂ) :
    Exact W c ↔ ∀ S ⊆ W, c S = ((2 : ℂ) ^ W.card)⁻¹ := by
  refine ⟨fun h _ hs => forced hw h hs, ?_⟩
  intro h L _ hL
  have he (A : Finset I) (ha : A ⊆ W) : moment W c A = unitMass A := by
    rw [← constant_moment ha, moment, moment]
    exact sum_congr rfl fun S hs => by rw [h S (mem_powerset.mp hs)]
  rw [← exact W L, ← restrict W _ _ he hL]
  exact (expression_sum W L W.powerset c parity).symm

def support (W : Finset I) (c : Finset I → ℂ) :=
  W.powerset.filter (fun S => c S ≠ 0)

theorem full_support {W : Finset I} (hw : W.Nonempty) {c : Finset I → ℂ}
    (h : Exact W c) : (support W c).card = 2 ^ W.card := by
  have he : support W c = W.powerset := by
    apply filter_true_of_mem
    intro S hs
    rw [forced hw h (mem_powerset.mp hs)]
    exact inv_ne_zero (pow_ne_zero _ (by norm_num))
  rw [he,card_powerset]

/-- m bits give 2^m witness labels. -/
theorem on_bits (m : ℕ) (c : Finset (Fin m → Bool) → ℂ)
    (h : Exact univ c) : (support univ c).card = 2 ^ (2 ^ m) := by
  rw [full_support univ_nonempty h]
  simp
end QGCT.Quadrature
