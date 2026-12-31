module

public import QGCT.Quantum.SurplusRatio

/-!
# A local test for every discarded gate

Choose one gain witnessing that a wire is dead. Test only the one
or two coordinates of that gain. While this test is active every
immediate consumer has the value it takes at the full assignment.
Other gains need not be simultaneously active.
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

structure Assignment (A : Finset (Gain C E)) where
  z : BitString n
  agree : ∀ p ∈ A, z p.i = p.b ∧ z p.j = p.b
  dummy : Fin n

lemma assignment (h : Pack A) (i : Fin n) : Nonempty (Assignment A) := by
  obtain ⟨z,hz⟩ := h.assign
  refine ⟨⟨z,?_,i⟩⟩
  intro p hp
  constructor
  · simpa [QGCT.BooleanSemantics.mix] using hz p hp p.i (by simp [Gain.labels]) z
  simpa [QGCT.BooleanSemantics.mix] using hz p hp p.j (by simp [Gain.labels]) z

def Owns (A : Finset (Gain C E)) (w : Wire n C.size) (p : Gain C E) :=
  p ∈ A ∧ ∃ g ∈ p.dead, w = .gate g

open Classical in
def watch (A : Finset (Gain C E)) (w : Wire n C.size) : Option (Gain C E) :=
  if h : ∃ p, Owns A w p then some h.choose else none

def test (x : BitString n) : Option (Gain C E) → Bool
  | none => false
  | some p => decide (x p.i = p.b ∧ x p.j = p.b)

def pins : Option (Gain C E) → Finset (Fin n)
  | none => ∅
  | some p => p.labels

lemma pins_card (p : Option (Gain C E)) : (pins p).card ≤ 2 := by
  cases p with
  | none => exact Nat.zero_le _
  | some p => exact p.label_count

lemma watch_some {p : Gain C E} (h : watch A w = some p) : Owns A w p := by
  classical
  unfold watch at h
  split at h
  · rename_i hs
    exact Option.some.inj h ▸ hs.choose_spec
  contradiction

lemma pins_used (A : Finset (Gain C E)) (w : Wire n C.size) :
    pins (watch A w) ⊆ used A := by
  cases h : watch A w with
  | none => exact empty_subset _
  | some p => exact subset_biUnion_of_mem Gain.labels (watch_some h).1

lemma watch_input (A : Finset (Gain C E)) (i : Fin n) : watch A (.input i) = none := by
  cases h : watch A (.input i) with
  | none => rfl
  | some p => obtain ⟨_,_,_,e⟩ := watch_some h;contradiction

lemma watch_output (A : Finset (Gain C E)) : watch A (C.outputs 0) = none := by
  cases h : watch A (C.outputs 0) with
  | none => rfl
  | some p =>
    obtain ⟨_,g,hg,e⟩ := watch_some h
    exact (p.out g hg e).elim

lemma watch_dead {p : Gain C E} (hp : p ∈ A) (hg : g ∈ p.dead) :
    watch A (.gate g) ≠ none := by
  classical
  rw [watch,dite_eq_left (show ∃ p, Owns A (.gate g) p from ⟨p,hp,g,hg,rfl⟩)]
  simp

lemma test_eq {z : BitString n} {p : Option (Gain C E)}
    (h : Scope.Fixed x z (pins p)) : test x p = test z p := by
  cases p with
  | none => rfl
  | some p => simp [test,h p.i (by simp [pins,Gain.labels]),h p.j (by simp [pins,Gain.labels])]

namespace Assignment

variable (M : Assignment A)

lemma false_iff (w : Wire n C.size) :
    test M.z (watch A w) = false ↔ watch A w = none := by
  cases h : watch A w with
  | none => simp [test]
  | some p =>
    have hh := M.agree p (watch_some h).1
    simp [test,hh]

lemma stable (hw : w ∈ args C g) (ht : test x (watch A w) = true) :
    traceAt C x (.gate g) = traceAt C M.z (.gate g) := by
  cases h : watch A w with
  | none => rw [h] at ht;contradiction
  | some p =>
    obtain ⟨hp,j,hj,rfl⟩ := watch_some h
    rw [h,test,decide_eq_true_eq] at ht
    obtain ⟨c,hc⟩ := p.sealed j hj g hw
    have he := M.agree p hp
    exact (hc _ ht.1 ht.2).trans (hc _ he.1 he.2).symm

end Assignment

end QGCT.Quantum.Localize
