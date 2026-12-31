module

public import QGCT.Cycles.Cleanup

/-!
# Extending simultaneous partial routes inside each tag class
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}
variable {D : Network α X} {π : Equiv.Perm X}

def Carries (S : Set α) (D : Network α X) (H : Y → Prop) (a b : Y → X) :=
  ∃ v : Equiv.Perm X, Flow S D 1 v ∧ ∀ i, H i → v (a i)=b i

variable {H : Y → Prop} {a b c : Y → X} {E : Network α X} {g : Stage α X}

theorem Carries.refl (a : Y → X) : Carries S [] H a a :=
  ⟨1,rfl,fun _ _ => rfl⟩

theorem Carries.append (h : Carries S D H a b) (h' : Carries S E H b c) :
    Carries S (D++E) H a c := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨w,hw,he'⟩ := h'
  exact ⟨w*v,hv.append (by simpa using hw.change_inputs v),fun i hi =>
    by rw [Equiv.Perm.mul_apply,he i hi,he' i hi]⟩

theorem Carries.single [Fintype Y]
    (ha : Function.Injective a) (hb : Function.Injective b)
    (he : ∀ i, H i → g.tag S (a i)=g.tag S (b i)) :
    Carries S [g] H a b := by
  suffices ∀ F : Finset Y, ∃ v : Equiv.Perm X, (∀ x, g.tag S x=g.tag S (v x)) ∧
      ∀ i∈F, H i → v (a i)=b i by
    obtain ⟨v,hv,h⟩ := this univ
    exact ⟨v,Flow.single hv,fun i => h i (mem_univ i)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨1,fun _ => rfl,by simp⟩
  | @insert j F hj ih =>
    obtain ⟨v,hv,h⟩ := ih
    by_cases hh : H j
    · let τ := Equiv.swap (v (a j)) (b j)
      have hτ : g.tag S (v (a j))=g.tag S (b j) := (hv _).symm.trans (he j hh)
      refine ⟨τ*v,fun x => (hv x).trans ?_,fun i hi hi' => ?_⟩
      · simp only [Equiv.Perm.mul_apply,τ,Equiv.swap_apply_def]
        split_ifs with h₁ h₂
        · rw [h₁,hτ]
        · rw [h₂,hτ]
        rfl
      rw [Equiv.Perm.mul_apply]
      rcases mem_insert.mp hi with rfl|hi
      · exact Equiv.swap_apply_left _ _
      have hn : i≠j := fun e => hj (e ▸ hi)
      rw [show τ (v (a i))=v (a i) from
        Equiv.swap_apply_of_ne_of_ne (v.injective.ne (ha.ne hn))
          (by rw [h i hi hi']; exact hb.ne hn),h i hi hi']
    refine ⟨v,hv,fun i hi hi' => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact (hh hi').elim
    exact h i hi hi'

end Switching

end QGCT.Cycles
