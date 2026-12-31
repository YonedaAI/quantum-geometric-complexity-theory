module

public import QGCT.Quantum.LocalizeLegal

/-!
# Computing the tests and the forced argument values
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

def value (x : BitString n) := M.program.trace interpretation x

lemma value_block (x : BitString n) (g : Fin C.size) (r : Fin 12) :
    M.value x (ref g r) = read (M.block g r) (M.value x) := by
  rw [← program_block]
  exact M.program.trace_gate _ _ _

lemma value_raw (x : BitString n) (p : Option (Gain C E)) :
    read (rawTest p) (M.value x) = if positive p then test x p else !(test x p) := by
  cases p with
  | none => rfl
  | some p =>
    rw [rawTest,read_join]
    exact (show ∀ b x y : Bool, logic (!b) x y =
      if b then decide (x = b ∧ y = b) else !(decide (x = b ∧ y = b)) by decide)
      p.b (x p.i) (x p.j)

lemma read_neg (w : Wire n s) (v : Wire n s → Bool) :
    read (negLine w) v = !(v w) := rfl

lemma value_test (x : BitString n) (g : Fin C.size) (p : Option (Gain C E))
    (i j : Fin 12) (hi : M.block g i = rawTest p) (hj : M.block g j = negLine (ref g i)) :
    M.value x (chooseWire g p i j) = test x p := by
  rw [chooseWire]
  split
  · rename_i e
    rw [value_block,hi,value_raw,ite_eq_left e]
  rename_i e
  rw [value_block,hj,read_neg,value_block,hi,value_raw,ite_eq_right e,Bool.not_not]

lemma value_six (x : BitString n) (g : Fin C.size) :
    M.value x (ref g 6) =
      (test x (watch A (.gate g)) || test x (watch A (M.child g 0))) := by
  rw [value_block,block,read_join,M.value_test x g _ 0 1 rfl rfl,
    M.value_test x g _ 2 3 rfl rfl]
  rfl

lemma value_seven (x : BitString n) (g : Fin C.size) :
    M.value x (ref g 7) = M.pulse x g := by
  rw [value_block,block,read_join,value_six,M.value_test x g _ 4 5 rfl rfl]
  rfl

lemma value_eight (x : BitString n) (g : Fin C.size) :
    M.value x (ref g 8) = !(M.pulse x g) := by
  rw [value_block,block,read_neg,value_seven]

lemma value_mask (x : BitString n) (g : Fin C.size) (r : Fin 2) :
    M.value x (ref g (index r)) = read (M.mask g r) (M.value x) := by
  fin_cases r <;> exact M.value_block x g _

lemma mask_value (x : BitString n) (g : Fin C.size) (r : Fin 2)
    (h : M.pulse M.z g = true) :
    M.value x (ref g (index r)) =
      if M.pulse x g then M.target g else M.value x (lift (M.child g r)) := by
  rw [value_mask,mask,ite_eq_left h,read_join]
  cases M.target g <;>
    simp [M.value_seven,M.value_eight,logic]

end Assignment

end QGCT.Quantum.Localize
