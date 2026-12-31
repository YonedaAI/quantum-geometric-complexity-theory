module

public import QGCT.Quantum.LocalizeCircuit

/-!
# Every added gate has a bounded local justification
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

namespace Assignment

variable (M : Assignment A)

private lemma mask_fixed (h : Scope.Fixed x M.z (M.localPins g)) (r : Fin 2) :
    M.value x (ref g (index r)) = M.value M.z (ref g (index r)) := by
  cases hz : M.pulse M.z g with
  | false => rw [value_mask,value_mask,mask,hz];rfl
  | true => rw [M.mask_value x _ r hz,M.mask_value M.z _ r hz,M.pulse_eq h,hz];rfl

theorem helper_fixed (h : Scope.Fixed x M.z (M.localPins g)) (i : Fin 12) (hi : i ≠ 11) :
    M.value x (ref g i) = M.value M.z (ref g i) := by
  have h₀ := test_eq (p:=watch A (.gate g)) (x:=x) (z:=M.z)
    (fun j hj => h j (mem_union_left _ (mem_union_left _ hj)))
  have h₁ := test_eq (p:=watch A (M.child g 0)) (x:=x) (z:=M.z)
    (fun j hj => h j (mem_union_left _ (mem_union_right _ hj)))
  have h₂ := test_eq (p:=watch A (M.child g 1)) (x:=x) (z:=M.z)
    (fun j hj => h j (mem_union_right _ hj))
  have p₀ : M.value x (ref g 0) = M.value M.z (ref g 0) := by
    rw [value_block,value_block,block,value_raw,value_raw,h₀]
  have p₁ : M.value x (ref g 2) = M.value M.z (ref g 2) := by
    rw [value_block,value_block,block,value_raw,value_raw,h₁]
  have p₂ : M.value x (ref g 4) = M.value M.z (ref g 4) := by
    rw [value_block,value_block,block,value_raw,value_raw,h₂]
  rcases (show ∀ k : Fin 12, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 by decide) i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p₀
  · rw [value_block,value_block,block,read_neg,read_neg,p₀]
  · exact p₁
  · rw [value_block,value_block,block,read_neg,read_neg,p₁]
  · exact p₂
  · rw [value_block,value_block,block,read_neg,read_neg,p₂]
  · rw [value_six,value_six,h₀,h₁]
  · rw [value_seven,value_seven,M.pulse_eq h]
  · rw [value_eight,value_eight,M.pulse_eq h]
  · exact M.mask_fixed h 0
  · exact M.mask_fixed h 1
  exact (hi rfl).elim

end Assignment

end QGCT.Quantum.Localize
