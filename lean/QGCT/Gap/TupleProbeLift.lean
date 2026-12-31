module

public import QGCT.Gap.TupleProbeToll

/-!
# Lifting a full exchange execution

All old gates, including gates whose outputs have become
constant or redundant, are charged just one. The old execution
can have arbitrary free comparisons and additional pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}


def up (k : ℕ) (S : Pool n) : Pool (n+(k+1)) := inputs _ ∪ lift k '' S

theorem up_mono (k : ℕ) (h : S ⊆ T) : up k S ⊆ up k T :=
  Set.union_subset_union Set.Subset.rfl (Set.image_mono h)

theorem up_union (k : ℕ) (S T : Pool n) : up k (S ∪ T) = up k S ∪ up k T := by
  unfold up
  rw [Set.image_union]
  ext g
  simp only [Set.mem_union]
  tauto

@[simp] theorem up_empty (n k : ℕ) : up k (∅ : Pool n) = inputs _ := by simp [up]

@[simp] theorem up_inputs (n k : ℕ) : up k (inputs n) = inputs _ := by
  apply Set.union_eq_self_of_subset_right
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨i.castAdd (k+1),rfl⟩

theorem up_gate (k : ℕ) (o : Op) (w : Fin (signature.Arity o) → BooleanFunction n)
    (hw : ∀ i, w i ∈ S) :
    Run (meters n k) {up k S} {up k (insert (applyGate o w) S)} 1 := by
  have he : up k (insert (applyGate o w) S) = insert (lift k (applyGate o w)) (up k S) := by
    rw [up,Set.image_insert_eq,Set.union_insert]
    rfl
  rw [he]
  exact issue_one (o:=o) (w:=fun i => lift k (w i))
    (fun i => Or.inr ⟨_,hw i,rfl⟩) rfl (lift_volume _)

theorem up_move (k : ℕ) (u : Move (Pool n)) (hu : u ∈ rules n) :
    Run (meters n k) (u.take.map (up k)) (u.give.map (up k)) u.cost := by
  rcases (mem_rules _).mp hu with rfl|⟨S,T,h,rfl⟩|⟨S,T,rfl⟩|⟨S,o,w,hw,rfl⟩
  · simp only [seed,Multiset.map_singleton,up_empty,up_inputs]
    exact .refl _
  · simp only [Batch.discard,Multiset.map_singleton]
    exact forget (up_mono k h)
  · simp only [exchange,Multiset.map_singleton,Multiset.map_add,up_union]
    have hi : up k (S ∩ T) ⊆ up k S ∩ up k T :=
      Set.subset_inter (up_mono _ Set.inter_subset_left) (up_mono _ Set.inter_subset_right)
    exact (swap (up k S) (up k T)).trans ((forget hi).left _)
  simp only [Batch.gate,Multiset.map_singleton]
  exact up_gate k o w hw

theorem up_run (k : ℕ) {A B : Multiset (Pool n)} (h : Run (rules n) A B c) :
    Run (meters n k) (A.map (up k)) (B.map (up k)) c := by
  induction h with
  | refl => exact .refl _
  | cons u hu Z _ ih =>
    rw [Multiset.map_add] at ih ⊢
    exact ((up_move k u hu).right _).trans ih

theorem up_batch (k : ℕ) (S : Pool n) (N : ℕ) :
    Run (meters n k) (N • {∅}) (N • {up k S}) (batchCost S N) := by
  have hh : Run (meters n k) (N • {inputs _}) (N • {up k S}) (batchCost S N) := by
    simpa only [Multiset.map_nsmul,Multiset.map_singleton,up_empty] using
      up_run k (produces_iff.mp (batchCost_spec S N))
  simpa only [mul_zero,zero_add] using ((read_seed n k).smul N).trans hh

end Probe

end QGCT.Gap.Tuple
