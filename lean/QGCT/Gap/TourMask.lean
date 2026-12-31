module

public import QGCT.Gap.TourRoute

/-!
# Partial assignments and orientations of a directed graph

A directed Hamiltonian cycle in the reversed graph corresponds
to the inverse cycle in the original graph.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

abbrev Mask (m : ℕ) := Fin (m*m) → Option Bool

variable {M : Mask m} {d : Bool} {x : BitString (m*m)} {e : Fin (m*m)}

def slot (d : Bool) (i j : Fin m) := if d then arc j i else arc i j

theorem slot_eq : slot d i j = slot d u v ↔ i = u ∧ j = v := by
  cases d <;> simp [slot,and_comm]

theorem slot_inj (d : Bool) (u : Fin m) : Function.Injective (slot d u) :=
  fun _ _ he => (slot_eq.mp he).2

def picture (d : Bool) (σ : Perm (Fin m)) : BitString (m*m) :=
  indexed fun i j => if d then decide (σ j = i) else decide (σ i = j)

@[simp] theorem picture_slot : picture d σ (slot d i j) = decide (σ i = j) := by
  cases d <;> simp [picture,slot]

def fill (M : Mask m) (x : BitString (m*m)) : BitString (m*m) := fun i => (M i).getD (x i)

theorem fill_none (h : M e = none) (x : BitString (m*m)) : fill M x e = x e := by
  simp [fill,h]

theorem fill_true (h : fill M x e = true) (hn : M e ≠ some true) : x e = true := by
  cases he : M e with
  | none => rwa [fill_none he] at h
  | some b =>
    cases b
    · simp [fill,he] at h
    exact (hn he).elim

def test (M : Mask m) : BooleanFunction (m*m) := directedHamiltonian m ∘ fill M

@[simp] theorem test_none (m : ℕ) : test (m := m) (fun _ => none) = directedHamiltonian m := rfl

theorem test_iff (d : Bool) :
    test M x = true ↔ ∃ σ ∈ cyclesOn (univ : Finset (Fin m)),
      ∀ i, fill M x (slot d i (σ i)) = true := by
  rw [test,← graph_univ,Function.comp_apply,graph_iff]
  cases d
  · simp [slot]
  have hh : ∀ τ : Perm (Fin m), τ ∈ cyclesOn univ → τ.symm ∈ cyclesOn univ := by
    intro τ hτ
    rw [mem_cyclesOn_univ] at *
    exact hτ.inv
  constructor
  · rintro ⟨τ,hτ,ht⟩
    refine ⟨_,hh τ hτ,fun i => ?_⟩
    simpa [slot] using ht (τ.symm i) (mem_univ _)
  rintro ⟨τ,hτ,ht⟩
  refine ⟨_,hh τ hτ,fun i _ => ?_⟩
  simpa [slot] using ht (τ.symm i)

def Clear (C : Fin m → Fin k) (H : Finset (Fin m)) (M : Mask m) :=
  ∀ i j, M (arc i j) ≠ none → C i ≠ C j ∧ (i ∈ H ∨ j ∈ H)

theorem Clear.slot (h : Clear C H M) (he : M (Tour.slot d i j) ≠ none) :
    C i ≠ C j ∧ (i ∈ H ∨ j ∈ H) := by
  cases d
  · exact h _ _ he
  have hh := h j i he
  exact ⟨hh.1.symm,hh.2.symm⟩

theorem Clear.mono (h : Clear C H M) (hs : H ⊆ S) : Clear C S M :=
  fun i j he => ⟨(h i j he).1,(h i j he).2.imp (fun hi => hs hi) (fun hj => hs hj)⟩

theorem Clear.free (h : Clear C H M) (hi : i ∉ H) (hj : j ∉ H) (d : Bool) :
    M (Tour.slot d i j) = none :=
  by_contra fun he => (h.slot he).2.elim hi hj

end QGCT.Gap.Slices.Cut.Tour
