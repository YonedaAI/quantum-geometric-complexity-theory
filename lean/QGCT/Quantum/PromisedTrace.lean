module

public import QGCT.Quantum.PromisedLegal

/-!
# Reading a guarded block
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

variable {n s : ℕ} {C : Circuit signature n 1} {H : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g : Fin C.size}
  {P : BitString n → Prop}

namespace Plan

variable (D : Plan C H z T)

lemma check (x : BitString n) (i : Option (Fin n)) :
    read (checkLine z i) (D.value x) = test z x i := by
  cases i with
  | none => rfl
  | some i =>
    rw [checkLine,test]
    split
    · rename_i e
      rw [read_join,logic_same]
      change x i = decide (x i = z i)
      simp [e]
    rename_i e
    change (!(x i)) = decide (x i = z i)
    simp [Bool.eq_false_iff.mpr e]

lemma controls (x : BitString n) (g : Fin C.size) (i : Fin 6) :
    D.value x (ref g ⟨i.val,by omega⟩) = test z x (D.pick g i) := by
  rw [value_block]
  fin_cases i <;> exact D.check x _

lemma line6 (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 6) = (D.value x (ref g 0) && D.value x (ref g 1)) := by
  rw [value_block]
  rfl

lemma line7 (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 7) = (D.value x (ref g 2) && D.value x (ref g 3)) := by
  rw [value_block]
  rfl

lemma line8 (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 8) = (D.value x (ref g 4) && D.value x (ref g 5)) := by
  rw [value_block]
  rfl

lemma line9 (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 9) = (D.value x (ref g 6) && D.value x (ref g 7)) := by
  rw [value_block]
  rfl

lemma line10 (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 10) = (D.value x (ref g 9) && D.value x (ref g 8)) := by
  rw [value_block]
  rfl

lemma complement (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 11) = !(D.value x (ref g 10)) := by
  rw [value_block]
  rfl

lemma check_bits (x : BitString n) (g : Fin C.size) (i : Fin 18) (h : i.val < 6) :
    D.value x (ref g i) = test z x (D.pick g ⟨i.val,h⟩) :=
  D.controls x g ⟨i.val,h⟩

lemma on_iff (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 10) = true ↔ Scope.Fixed x z (D.pins g) := by
  rw [← D.all_iff,line10,line9,line8,line7,line6,D.check_bits x g 0 (by decide),
    D.check_bits x g 1 (by decide),
    D.check_bits x g 2 (by decide),
    D.check_bits x g 3 (by decide),
    D.check_bits x g 4 (by decide),
    D.check_bits x g 5 (by decide)]
  simp only [Bool.and_eq_true]
  constructor
  · intro h i
    fin_cases i <;> first | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2.1 | exact h.1.2.2 | exact h.2.1 | exact h.2.2
  exact fun h => ⟨⟨⟨h _,h _⟩,⟨h _,h _⟩⟩,h _,h _⟩

lemma operand_value (x : BitString n) (g : Fin C.size) (j : Fin 2) :
    D.value x (ref g (operand j)) =
      (D.value x (ref g 11) && D.value x (transfer (D.source g j))) := by
  rw [value_block]
  fin_cases j <;> rfl

lemma actual (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 14) =
      interpretation (C.program.lines g).op (fun a => D.value x (ref g 11) &&
        D.value x (transfer ((C.program.lines g).wires a))) := by
  rw [value_block]
  change interpretation (C.program.lines g).op
    (fun a => D.value x (ref g (operand (place g a)))) = _
  apply congrArg
  funext a
  rw [operand_value,D.source_place]

lemma retained (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 15) = (D.value x (ref g 11) && D.value x (ref g 14)) := by
  rw [value_block]
  rfl

lemma substitute (x : BitString n) (g : Fin C.size) :
    D.value x (ref g 16) = (D.value x (ref g 10) &&
      targetValue (D.value x ∘ transfer) (D.target g)) := by
  rw [value_block]
  change read (D.candidate g) (D.value x) = _
  rw [candidate]
  cases D.target g with
  | inr w => rfl
  | inl b =>
    cases b
    · exact (Bool.and_false _).symm
    rw [read_join,logic_same,targetValue,Bool.and_true]

lemma last_value (x : BitString n) (hg : g ∉ H) :
    D.value x (ref g 17) = (D.value x (ref g 15) || D.value x (ref g 16)) := by
  rw [value_block]
  change read (last H g) (D.value x) = _
  rw [last,ite_eq_right hg]
  rfl

end Plan

end QGCT.Quantum.Promised
