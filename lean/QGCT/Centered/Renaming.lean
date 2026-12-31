module

public import QGCT.Centered.Arithmetic

/-!
# Fixed changes of the row and label alphabets
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
variable {I J T : Type*} {F G : I → J}

namespace Clock

variable {X Y : Type*} {t : ℕ} (c : Clock t F G) (e : X ≃ I) (u : J ≃ Y)

def conjugate : Equiv.Perm X := (e.trans c.move).trans e.symm

lemma conjugate_pow (x : X) (r : ℕ) :
    e ((c.conjugate e ^ r) x) = (c.move ^ r) (e x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ' c.move,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    simp only [conjugate,Equiv.trans_apply,Equiv.apply_symm_apply] at ih ⊢
    rw [ih]

def rename : Clock t (u ∘ F ∘ e) (u ∘ G ∘ e) where
  pos := c.pos
  move := c.conjugate e
  link i := by simp [conjugate,c.link (e i)]
  long y := c.long (u.symm y)
  constant i := by simp only [Function.comp_apply, Equiv.symm_apply_apply];exact c.constant _
  height y := c.height (u.symm y)
  high i hi := by
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at *
    obtain ⟨ha,hb,hc⟩ := c.high _ hi
    exact ⟨ha,hb,e.injective ((c.conjugate_pow e _ _).trans hc)⟩
  low i hi := by
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at *
    obtain ⟨ha,hb,hc⟩ := c.low _ hi
    exact ⟨ha,hb,e.injective ((c.conjugate_pow e _ _).trans hc)⟩

theorem short_rename [Fintype I] [Fintype X] :
    (c.rename e u).shortCount = c.shortCount := by
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv e ?_
  intro x
  simp [rename]

end Clock
end QGCT.Centered
