module

public import QGCT.Cycles.Carries

/-!
# Routing one active check through an unoccupied track
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

variable {H : Y → Prop} {a b : Y → X} {g h : Stage α X}

theorem Carries.detour [Fintype Y] (j : Y)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (he : ∀ i, i≠j → a i=b i)
    (ht : H j → ∃ x, (∀ i, i≠j → a i ≠ x) ∧
      g.tag S (a j)=g.tag S x ∧ h.tag S x=h.tag S (b j)) :
    Carries S [g,h] H a b := by
  by_cases hj : H j
  · obtain ⟨x,hx,hg,hh⟩ := ht hj
    let d := fun i => if i=j then x else a i
    have hd : Function.Injective d := by
      intro i k hik
      unfold d at hik
      split_ifs at hik with hi hk hk'
      · exact hi.trans hk.symm
      · exact (hx k hk hik.symm).elim
      · exact (hx i hi hik).elim
      exact ha hik
    have h₁ : Carries S [g] H a d := Carries.single ha hd (by
      intro i _
      by_cases hi : i=j
      · simpa [d,hi] using hg
      simp [d,hi])
    apply h₁.append (E:=[h])
    apply Carries.single hd hb
    intro i _
    by_cases hi : i=j
    · simpa [d,hi] using hh
    simp [d,hi,he i hi]
  have h₁ : Carries S [g] H a a := Carries.single ha ha (fun _ _ => rfl)
  apply h₁.append (E:=[h])
  apply Carries.single ha hb
  intro i hi
  rw [he i (fun hh => hj (hh ▸ hi))]

end Switching

end QGCT.Cycles
