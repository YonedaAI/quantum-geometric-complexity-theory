module

public import QGCT.Gap.PairBlocks

/-!
# Single outputs on disjoint blocks

A readout is any Boolean function matching the specified
weight-one and weight-two rows. The canonical example
is a disjunction of copies of the seven-variable output.
Extra coordinates outside the tested blocks are permitted.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {c : I × Vertex ↪ Fin n}

variable {f : Wire n}

def restrict (c : I × Vertex ↪ Fin n) (S : Finset I) : ↥S × Vertex ↪ Fin n :=
  ((Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)).trans c

theorem Reads.restrict (h : Reads (system c) f) (S : Finset I) :
    Reads (system (restrict c S)) f := by
  constructor
  · exact fun i => h.point (i.1.val,i.2)
  intro i j
  change f (line (c (i.1.val,i.2)) (c (j.1.val,j.2))) = true ↔ i.1 = j.1 ∧ Edge i.2 j.2
  exact (h.pair (i.1.val,i.2) (j.1.val,j.2)).trans
    (and_congr_left' Subtype.val_inj)

/-- The disjunction of one copy per block. -/
def combined (c : I × Vertex ↪ Fin n) : Wire n :=
  fun x => decide (∃ i, seven (fun v => x (c (i,v))) = true)

theorem combined_zero (c : I × Vertex ↪ Fin n) : combined c (ground n) = false := by
  simp [combined,ground,show seven (fun _ => false) = false from seven_zero]

theorem combined_reads (c : I × Vertex ↪ Fin n) : Reads (system c) (combined c) := by
  constructor
  · rintro ⟨i,u⟩
    change combined c (point (c (i,u))) = false
    rw [combined,decide_eq_false_iff_not]
    rintro ⟨j,hj⟩
    by_cases h : j = i
    · subst j
      simp [point] at hj
      exact Bool.noConfusion ((seven_unit u).symm.trans hj)
    simp [point,h] at hj
    exact Bool.noConfusion (seven_zero.symm.trans hj)
  rintro ⟨i,u⟩ ⟨j,v⟩
  change combined c (line (c (i,u)) (c (j,v))) = true ↔ i = j ∧ Edge u v
  have eq (k : I) : (fun l => line (c (k,u)) (c (k,v)) (c (k,l))) = QGCT.Gap.pair u v := by
    funext l
    simp [line,QGCT.Gap.pair]
  rw [combined,decide_eq_true_iff]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hi : k = i <;> by_cases hj : k = j
    · subst i j
      rw [eq] at hk
      exact ⟨rfl,hk⟩
    · subst i
      simp [line,hj] at hk
      exact Bool.noConfusion ((seven_unit u).symm.trans hk)
    · subst j
      simp [line,hi] at hk
      exact Bool.noConfusion ((seven_unit v).symm.trans hk)
    simp [line,hi,hj] at hk
    exact Bool.noConfusion (seven_zero.symm.trans hk)
  rintro ⟨rfl,he⟩
  exact ⟨i,by rw [eq]; exact he⟩

theorem Reads.all (h : Reads (system c) f) (hs : Function.Surjective c) : AllInputs f := by
  intro i
  obtain ⟨v,rfl⟩ := hs i
  obtain ⟨j,hj,_⟩ := (system c).escapes v v
  refine ⟨line (c v) (c j),PairTests.point (c j),?_,?_⟩
  · exact ne_of_eq_of_ne ((h.pair v j).mpr hj) (ne_of_ne_of_eq (by decide : true ≠ false) (h.point j).symm)
  intro l hl
  by_contra hn
  exact hl (by simp [line,PairTests.point,hn])

theorem Reads.nonbase (h : Reads (system c) f) (hs : Function.Surjective c) : f ∉ base n := by
  intro hf
  obtain ⟨i,rfl⟩ := mem_base.mp hf
  obtain ⟨v,rfl⟩ := hs i
  simpa [system,source,PairTests.point] using h.point v

theorem Reads.nonzero [Nonempty I] (h : Reads (system c) f) : f ≠ fun _ => false := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,hj,_⟩ := (system c).escapes (i,0) (i,0)
  rintro rfl
  exact Bool.noConfusion ((h.pair (i,0) j).mpr hj)

end QGCT.Gap.PairTests
