module

public import QGCT.Routing.Rails

/-!
# Temporal routing implements an existential-universal-existential predicate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

variable [DecidableEq I]

abbrev Port (I : Type*) (n : ℕ) (J : Type*) := (I ⊕ I) ⊕ I × Fin n × J

def gate (B : Checks I n J) : Port I n J → Stage Unit (Track I n)
  | .inl (.inl i) => contact start (atPos i 0) true
  | .inl (.inr i) => contact (atPos i (Fin.last n)) finish true
  | .inr (i,h,k) => contact (atPos i h.castSucc) (atPos i h.succ) (B i h k)

theorem gate_safe {B : Checks I n J} (hb : ¬Valid B) (p : Port I n J) :
    Respects (allowed B) (gate B p) := by
  rcases p with (i | i) | ⟨i,h,k⟩
  · exact respects _ (fun _ => iff_of_true trivial (allowed_zero B i))
  · exact respects _ (fun _ => iff_of_false (fun h => hb (allowed_end B i h)) hb)
  exact respects _ (adjacent B i h k)

variable [Fintype I] [Fintype J] (B : Checks I n J)

def sweep : Network Unit (Track I n) := univ.toList.map (gate B)

theorem contains_gate (p : Port I n J) : gate B p ∈ sweep B :=
  List.mem_map.mpr ⟨p,by simp,rfl⟩

def channels := passes (sweep B) (n + 2)

theorem along (i : I) (hi : ∀ h, ∃ k, B i h k = true) (j : Fin (n+1)) :
    atPos i j ∈ reach Set.univ (passes (sweep B) (j.val+1)) {start} := by
  induction j using Fin.induction with
  | zero =>
    exact step (k:=0) (contains_gate B (.inl (.inl i))) rfl (by rfl)
  | succ h ih =>
    obtain ⟨k,hk⟩ := hi h
    exact step (contains_gate B (.inr (i,h,k))) hk ih

theorem validity : finish ∈ reach Set.univ (channels B) {start} ↔ Valid B := by
  constructor
  · intro h
    by_contra hb
    have hc : ∀ g ∈ sweep B, Respects (allowed B) g := by
      intro g hg
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
      exact gate_safe hb p
    exact hb (safe (U:={start}) (Set.singleton_subset_iff.mpr trivial) hc (n+2) h)
  rintro ⟨i,hi⟩
  exact step (contains_gate B (.inl (.inr i))) rfl (along B i hi (Fin.last n))
end QGCT.Routing
