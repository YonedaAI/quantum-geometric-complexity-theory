module

public import QGCT.Gap.DualLift

/-!
# The first gate breaking self-duality is free on one extension

Each original gate costs at most one in both self-dual extensions.
Unless the target is already self-dual, some paid gate is not NOT.
Choose the orientation in which that gate requires no complement.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n s : ℕ} {S T : Pool n} {f : BooleanFunction n}

def sideCost (a c : Bool) := if c = a then 0 else 1

def liftedCost (a : Bool) : Op → ℕ
  | .not => 1
  | .const c => sideCost a c
  | .and => sideCost a false
  | .or => sideCost a true

theorem liftedCost_le (a : Bool) (o : Op) : liftedCost a o ≤ 1 := by
  cases o <;> simp [liftedCost,sideCost] <;> split <;> decide

theorem liftedCost_free (o : Op) (h : o ≠ .not) : ∃ a : Bool, liftedCost a o = 0 := by
  cases o with
  | not => contradiction
  | const c => exact ⟨c,by simp [liftedCost,sideCost]⟩
  | and => exact ⟨false,rfl⟩
  | or => exact ⟨true,rfl⟩

theorem dualWire_control (a c : Bool) (U : Pool (n+1)) :
    profileCost 2 (insert (dualWire a (fun _ : BitString n => c)) U) ≤
      profileCost 2 U + sideCost a c := by
  let W := inputs (n+1) ∪ U
  have hw : control n ∈ W := Or.inl ⟨0,rfl⟩
  have he : profileCost 2 W = profileCost 2 U := profileCost_inputs _ _
  rw [dualWire_const,sideCost]
  split
  · rw [add_zero,← he]
    exact profileCost_mono _ (Set.insert_subset hw Set.subset_union_right)
  rw [← he]
  exact (profileCost_mono 2 (Set.insert_subset_insert Set.subset_union_right)).trans
    (profileCost_gate W .not (fun _ => control n) (fun _ => hull_extensive _ _ hw))

theorem lifted_from_control (a c : Bool) (S : Pool n) {g : BooleanFunction n}
    (hg : dualWire a g ∈ hull 2 (insert (dualWire a (fun _ : BitString n => c))
      (hull 2 (dualSystem a S)))) :
    profileCost 2 (dualSystem a (insert g S)) ≤ profileCost 2 (dualSystem a S) + sideCost a c := by
  have hh := dualWire_control a c (hull 2 (dualSystem a S))
  rw [(profileCost_invariant _ _).hull_eq] at hh
  apply le_trans _ hh
  apply profileCost_subset
  rw [dualSystem,Set.image_insert_eq]
  exact Set.insert_subset hg ((hull_extensive _ _).trans
    ((Set.subset_insert _ _).trans (hull_extensive _ _)))

theorem dualSystem_gate (a : Bool) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ hull 2 S) :
    profileCost 2 (dualSystem a (insert (applyGate o v) S)) ≤
      profileCost 2 (dualSystem a S) + liftedCost a o := by
  have hh (i) := dualSystem_hull a (hv i)
  cases o with
  | not =>
    have he : dualSystem a (insert (applyGate .not v) S) =
        insert (fun x => !(dualWire a (v 0) x)) (dualSystem a S) := by
      rw [dualSystem,Set.image_insert_eq,← dualWire_neg]
      rfl
    rw [he]
    exact profileCost_gate _ .not (fun _ => dualWire a (v 0)) (fun _ => hh 0)
  | const c =>
    exact lifted_from_control a c S (hull_extensive _ _ (Set.mem_insert _ _))
  | and =>
    apply lifted_from_control a false S
    change dualWire a (fun x => v 0 x && v 1 x) ∈ _
    rw [dualWire_and]
    exact median_invisible (Set.mem_insert_of_mem _ (hh 0))
      (Set.mem_insert_of_mem _ (hh 1)) (Set.mem_insert _ _)
  | or =>
    apply lifted_from_control a true S
    change dualWire a (fun x => v 0 x || v 1 x) ∈ _
    rw [dualWire_or]
    exact median_invisible (Set.mem_insert_of_mem _ (hh 0))
      (Set.mem_insert_of_mem _ (hh 1)) (Set.mem_insert _ _)

theorem Trace.dual_bounds (h : Trace 2 S s) :
    (∀ a, profileCost 2 (dualSystem a S) ≤ s) ∧
    (¬ DualPool S → ∃ a, profileCost 2 (dualSystem a S) < s) := by
  induction h with
  | start =>
    exact ⟨fun a => (profileCost_mono 2 (dualSystem_inputs a n)).trans
      (profilePrice (n+1) 2).free.le,fun hh => (hh (dual_inputs _)).elim⟩
  | @gate U j _ o v hv ih =>
    have hu (a) := dualSystem_gate a U o v hv
    refine ⟨fun a => (hu a).trans (Nat.add_le_add (ih.1 a) (liftedCost_le a o)),?_⟩
    intro ht
    by_cases hs : DualPool U
    · have hn : o ≠ .not := by
        intro he
        subst o
        apply ht
        intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact (hs.hull _ (hv 0)).neg
        exact hs f hf
      obtain ⟨a,ha⟩ := liftedCost_free o hn
      exact ⟨a,(hu a).trans_lt (by rw [ha,add_zero]; exact Nat.lt_succ_of_le (ih.1 a))⟩
    obtain ⟨a,ha⟩ := ih.2 hs
    exact ⟨a,(hu a).trans_lt (Nat.add_lt_add_of_lt_of_le ha (liftedCost_le _ _))⟩

theorem dual_bounds (S : Pool n) :
    (∀ a, inversions (dualSystem a S) ≤ profileCost 2 S) ∧
    (¬ DualPool S → ∃ a, inversions (dualSystem a S) < profileCost 2 S) := by
  obtain ⟨U,hu,hs⟩ := profileCost_spec 2 S
  have h (a) : inversions (dualSystem a S) ≤ profileCost 2 (dualSystem a U) :=
    (two_row_comparison _).1.trans (profileCost_subset (dualSystem_mono a hs))
  refine ⟨fun a => (h a).trans (hu.dual_bounds.1 a),?_⟩
  intro ht
  obtain ⟨a,ha⟩ := hu.dual_bounds.2 (fun hh => ht (hh.hull.subset hs))
  exact ⟨a,(h a).trans_lt ha⟩

end QGCT.Gap.Slices
