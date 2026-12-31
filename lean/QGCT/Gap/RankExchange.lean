module

public import QGCT.Gap.WeightedExchange

/-!
# Relative inversion synthesis between arbitrary pools

Enumerate every available wire as an input to a relative circuit.
A descent rank for two finite preorders gives a native circuit by
CSLib Frontier's relative Markov construction. Replay it in one pool,
with the original functions substituted at its inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m k : ℕ} {S T : Pool n}

theorem relative_run (w : Op → ℕ) (a : BitString n → BitString m)
    (ha : ∀ j, (fun x => a x j) ∈ S) {g : ℕ} (c : Program signature m g) :
    Run (weightedRules w n) {S} {interpreted S a (available interpretation c)} (c.cost w) := by
  induction c with
  | empty =>
    apply weighted_discard_run
    apply Set.union_subset Set.Subset.rfl
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    cases i with
    | input j => exact ha j
    | gate j => exact Fin.elim0 j
  | @gate s c line ih =>
    let U := interpreted S a (available interpretation c)
    let v := fun i => c.wireFunction interpretation (line.wires i) ∘ a
    have hv (i) : v i ∈ U := Or.inr ⟨_,⟨line.wires i,rfl⟩,rfl⟩
    refine (ih.trans (weighted_gate_run w U line.op v hv)).trans (weighted_discard_run w ?_)
    apply Set.union_subset (Set.subset_union_left.trans (Set.subset_insert _ _))
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    cases i with
    | input j => exact Set.mem_insert_of_mem _ (Or.inl (ha j))
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        apply Set.mem_insert_iff.mpr
        left
        rw [Program.wireFunction_gate,Program.gateFunction_gate_last]
        rfl
      | cast j =>
        apply Set.mem_insert_of_mem
        exact Or.inr ⟨_,⟨.gate j,rfl⟩,by rw [Program.wireFunction_gate,Program.wireFunction_gate,
          Program.gateFunction_gate_castSucc]⟩

def numbered (S : Pool n) (x : BitString n) : BitString (Fintype.card ↥S) :=
  fun i => ((Fintype.equivFin ↥S).symm i).val x

theorem numbered_le (S : Pool n) (x y : BitString n) :
    numbered S x ≤ numbered S y ↔ precedes S x y := by
  constructor
  · intro h f hf
    have hh := h (Fintype.equivFin ↥S ⟨f,hf⟩)
    simp only [numbered,Equiv.symm_apply_apply] at hh
    exact Bool.le_iff_imp.mp hh
  intro h i
  exact Bool.le_iff_imp.mpr (h _ ((Fintype.equivFin ↥S).symm i).property)

theorem rank_run (r : BitString n → ℕ)
    (hm : ∀ x y, precedes S x y → r x ≤ r y)
    (he : ∀ x y, precedes S x y → r x = r y → precedes T x y)
    (hk : ∀ x, r x < 2^k) :
    ∃ c ≤ k, Run (weightedRules notCost n) {S} {T} c := by
  have hr : IsDescentRank (numbered S) (numbered T) r := by
    refine ⟨fun x y h => hm x y ((numbered_le S _ _).mp h),?_⟩
    intro x y h hxy
    exact (numbered_le T _ _).mpr (he x y ((numbered_le S _ _).mp h) hxy)
  obtain ⟨c,hc,hu⟩ := exists_computesFrom_of_descentRank (numbered S) (numbered T) r hr hk
  have hs (i) : (fun x => numbered S x i) ∈ S := ((Fintype.equivFin ↥S).symm i).property
  refine ⟨_,hu,(relative_run notCost (numbered S) hs c.program).trans (weighted_discard_run _ ?_)⟩
  intro f hf
  let j := Fintype.equivFin ↥T ⟨f,hf⟩
  refine Or.inr ⟨_,⟨c.outputs j,rfl⟩,funext fun x => ?_⟩
  have hh := congrFun (hc x) j
  simpa only [numbered,j,Equiv.symm_apply_apply] using! hh

theorem monotone_run (h : ∀ x y, precedes S x y → precedes T x y) :
    Run (weightedRules notCost n) {S} {T} 0 := by
  obtain ⟨c,hc,hu⟩ := rank_run (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun x y he _ => h x y he) (k := 0) (by simp)
  exact Nat.eq_zero_of_le_zero hc ▸ hu

theorem rank_prepare (r : BitString n → ℕ) (hm : Monotone r)
    (he : ∀ x y, x ≤ y → r x = r y → precedes S x y)
    (hk : ∀ x, r x < 2^k) :
    ∃ c ≤ k, Run (weightedRules notCost n) {∅} {S} c := by
  obtain ⟨c,hc,hu⟩ := rank_run (S := inputs n) r
    (fun _ _ h => hm (h.le Set.Subset.rfl)) (fun x y h => he x y (h.le Set.Subset.rfl)) hk
  exact ⟨_,hc,by simpa using (weighted_seed_run notCost n).trans hu⟩

end QGCT.Gap.Slices
