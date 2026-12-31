module

public import QGCT.Gap.TupleSparseRel

/-!
# Charging all color classes once

Compute one OR per class, sharing a single false value among
all empty classes. The total number of occurrences is kR.
Intersecting exactly R classes recovers each old column.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Slices.Lift (Post batch_mono)
open Bundle (fiber mem_fiber anyOf anyOf_post total)
variable {F : Family k q R}

abbrev Query (q R : ℕ) := Fin R × Fin q

def answer (v : Fin k → BooleanFunction n) (F : Family k q R)
    (c : Query q R) := anyOf v (fiber (F c.1) c.2)

def supplied (S : Pool n) := S ∪ {fun _ => false}

theorem stock (S : Pool n) : Bound (supplied S) S 1 1 := by
  intro N
  rw [one_mul]
  exact (Voting.batch_union _ _ _).trans
    (Nat.add_le_add_left ((batchCost_upper _ _).trans
      (Nat.mul_le_mul_left _ (cost_from_inputs (Synthesis.const false)))) _)

theorem answer_post (v : Fin k → BooleanFunction n) (F : Family k q R)
    (c : Query q R) :
    Post (supplied (Set.range v)) (answer v F c) (fiber (F c.1) c.2).card := by
  unfold answer
  rcases eq_empty_or_nonempty (fiber (F c.1) c.2) with h|h
  · rw [h,card_empty,show anyOf v ∅ = fun _ => false by funext; simp [anyOf]]
    exact Post.wire (Or.inr rfl)
  have hu (i : Fin k) : Post (supplied (Set.range v)) (v i) 0 :=
    Post.wire (Or.inl (Set.mem_range_self _))
  exact grow (anyOf_post hu _ h) (by simp)

theorem total_classes (F : Family k q R) :
    (∑ c : Query q R, (fiber (F c.1) c.2).card) = R*k := by
  rw [Fintype.sum_prod_type]
  simp [total]

theorem forward (v : Fin k → BooleanFunction n) (F : Family k q R) :
    Bound (Set.range (answer v F)) (Set.range v) 1 (R*k+1) := by
  have hh := (after (answer_post v F)).trans (stock _)
  simpa only [total_classes,one_mul,Nat.add_comm 1 (R*k)] using hh

def allOf (a : Fin R → BooleanFunction n) (I : Finset (Fin R)) : BooleanFunction n :=
  fun x => decide (∀ r ∈ I, a r x = true)

theorem allOf_post {a : Fin R → BooleanFunction n} (ha : ∀ i, a i ∈ S)
    (I : Finset (Fin R)) (hI : I.Nonempty) : Post S (allOf a I) (I.card-1) := by
  induction I using Finset.induction_on with
  | empty => exact (not_nonempty_empty hI).elim
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty I with rfl|h
    · rw [show allOf a (insert i ∅) = a i by funext x; simp [allOf]]
      exact Post.wire (ha i)
    have he : allOf a (insert i I) = fun x => a i x && allOf a I x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [allOf]
    have hu := card_pos.mpr h
    rw [he,show I.card+1-1 = 0+(I.card-1)+1 by omega]
    exact (Post.wire (ha i)).and (ih h)

theorem decode (hF : Separates v F) (i : Fin k) :
    v i = allOf (fun r => answer v F (r,F r i)) univ := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [hF i x,allOf,answer,anyOf,decide_eq_true_eq,mem_univ,true_implies,mem_fiber]
  exact forall_congr' fun r => exists_congr fun j => and_comm.trans (and_congr eq_comm Iff.rfl)

theorem recover (hF : Separates v F) (hR : 0 < R) :
    Bound (Set.range v) (Set.range (answer v F)) 1 (k*(R-1)) := by
  have hh (i) : Post (Set.range (answer v F)) (v i) (R-1) := by
    rw [decode hF i]
    have hu := allOf_post (S:=Set.range (answer v F)) (a:=fun r => answer v F (r,F r i))
      (fun _ => Set.mem_range_self _) univ ⟨⟨0,hR⟩,mem_univ _⟩
    simpa using hu
  simpa using after hh

end Sparse

end QGCT.Gap.Tuple