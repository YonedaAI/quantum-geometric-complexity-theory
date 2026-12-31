module

public import QGCT.Quantum.LocalizeWatch

/-!
# Protected traces and the local Boolean equations

A wire takes its original value except when its own test is active.
A gate can be forced to its value at the common assignment whenever
its own test or the test at either predecessor is active. At most
six pinned coordinates determine these three tests.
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

def child (g : Fin C.size) (r : Fin 2) : Wire n C.size :=
  if h : r.val < signature.Arity (C.program.lines g).op then
    (C.program.lines g).wires ⟨r.val,h⟩ else .input M.dummy

def place (g : Fin C.size) (a : Fin (signature.Arity (C.program.lines g).op)) : Fin 2 :=
  ⟨a.val,lt_of_lt_of_le a.isLt (Unbranched.arity_le_two _)⟩

lemma child_wire (g : Fin C.size) (a : Fin (signature.Arity (C.program.lines g).op)) :
    M.child g (place (C:=C) g a) = (C.program.lines g).wires a :=
  dite_eq_left a.isLt

lemma child_prior (g : Fin C.size) (r : Fin 2) :
    (M.child g r).rank ≤ g.val := by
  rw [child]
  split
  · exact legal C g _
  exact Nat.zero_le _

def signal (x : BitString n) (w : Wire n C.size) :=
  if test x (watch A w) then traceAt C M.z w else traceAt C x w

def pulse (x : BitString n) (g : Fin C.size) :=
  (test x (watch A (.gate g)) || test x (watch A (M.child g 0))) ||
    test x (watch A (M.child g 1))

def localPins (g : Fin C.size) :=
  pins (watch A (.gate g)) ∪ pins (watch A (M.child g 0)) ∪ pins (watch A (M.child g 1))

lemma localPins_size (g : Fin C.size) : (M.localPins g).card ≤ 6 := by
  unfold localPins
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (pins_card _) (pins_card _))) (pins_card _))

lemma localPins_sub (g : Fin C.size) : M.localPins g ⊆ used A :=
  union_subset (union_subset (pins_used _ _) (pins_used _ _)) (pins_used _ _)

lemma pulse_eq (h : Scope.Fixed x M.z (M.localPins g)) : M.pulse x g = M.pulse M.z g := by
  rw [pulse,pulse]
  refine congrArg₂ Bool.or (congrArg₂ Bool.or ?_ ?_) ?_
  · exact test_eq (fun i hi => h i (mem_union_left _ (mem_union_left _ hi)))
  · exact test_eq (fun i hi => h i (mem_union_left _ (mem_union_right _ hi)))
  · exact test_eq (fun i hi => h i (mem_union_right _ hi))

lemma stable_child {r : Fin 2} (h : test x (watch A (M.child g r)) = true) :
    traceAt C x (.gate g) = traceAt C M.z (.gate g) := by
  rw [child] at h
  split at h
  · exact M.stable (mem_image_of_mem _ (mem_univ _)) h
  rw [watch_input] at h
  contradiction

lemma pulse_on (h : M.pulse x g = true) :
    M.signal x (.gate g) = traceAt C M.z (.gate g) := by
  simp only [pulse,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · simp [signal,h]
  · simp [signal,M.stable_child h]
  simp [signal,M.stable_child h]

lemma pulse_off (h : M.pulse x g = false) :
    test x (watch A (.gate g)) = false ∧
      ∀ w ∈ args C g, test x (watch A w) = false := by
  simp only [pulse,Bool.or_eq_false_iff] at h
  refine ⟨h.1.1,?_⟩
  intro w hw
  obtain ⟨a,_,rfl⟩ := mem_image.mp hw
  rw [← M.child_wire]
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (place (C:=C) g a) with he | he
  · rw [he];exact h.1.2
  rw [he];exact h.2

lemma inactive (h : M.pulse M.z g = false) (x : BitString n) :
    M.pulse x g = false := by
  simp only [pulse,Bool.or_eq_false_iff,M.false_iff] at h
  simp [pulse,h.1.1,h.1.2,h.2,test]

lemma inactive_trace (h : M.pulse M.z g = false) (x : BitString n) :
    M.signal x (.gate g) = traceAt C x (.gate g) ∧
      ∀ w ∈ args C g, M.signal x w = traceAt C x w := by
  have hh := M.pulse_off (M.inactive h x)
  exact ⟨ite_eq_right (by simp [hh.1]),fun w hw => ite_eq_right (by simp [hh.2 _ hw])⟩

end Assignment

end QGCT.Quantum.Localize
