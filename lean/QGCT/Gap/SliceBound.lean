module

public import QGCT.Gap.SliceRound

/-!
# Shared-DAG ceiling for prices with small local increments

Slicing is applied to actual sets of available wires, so this bound
permits the slice price to depend on every slice, with all selector
labels retained. There is no submodularity hypothesis.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {ι : Type*} {m n s b δ : ℕ} {p : Pool m → ℕ} {φ : ι → BitString n → BitString m}
  {S T : Pool m}

theorem LocalBound.simulate (h : LocalBound φ p δ) (hp : GateBudget p b) (hi : Independent φ)
    (U : ι → Pool n) (hu : ∀ i, poolCost (U i) ≤ s) :
    ∃ T, HasConstants T ∧ p T ≤ (3*s+2)*b + 5*s*δ ∧ ∀ i, U i ⊆ slice φ i T := by
  induction s generalizing U with
  | zero =>
    obtain ⟨T,ht,hc,hb⟩ := hp.constants
    refine ⟨T,hc,by simpa using hb,fun i => ?_⟩
    have hh : U i ⊆ inputs n := by
      have hh : ∃ c : Program signature n 0, U i ⊆ available interpretation c := by
        rw [← Nat.eq_zero_of_le_zero (hu i)]
        exact poolCost_spec _
      obtain ⟨c,hc⟩ := hh
      cases c with
      | empty =>
        apply hc.trans
        rintro _ ⟨w,rfl⟩
        cases w with
        | input j => exact ⟨j,rfl⟩
        | gate j => exact Fin.elim0 j
    exact hh.trans ((hi.projections i).trans (slice_mono φ i ht))
  | succ s ih =>
    choose V q hv hq he using fun i => predecessor (U i) (hu i)
    obtain ⟨T,hc,hb,ht⟩ := ih V hv
    obtain ⟨R,hr,hu',ha⟩ := h.round hp hi hc q (fun i => (hq i).mono (ht i))
    refine ⟨R,hc.mono hr,?_,fun i =>
      (he i).trans (Set.insert_subset (ha i) ((ht i).trans (slice_mono φ i hr)))⟩
    linarith only [hb,hu']

theorem LocalBound.finish_aux (h : LocalBound φ p δ) (U : Finset (BooleanFunction m))
    (hu : ∀ f ∈ U, Seen φ T f) :
    p ((U : Set _) ∪ T) ≤ p T + U.card * δ := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert f U hf ih =>
    have hh := ih (fun x hx => hu x (mem_insert_of_mem hx))
    have hs := h _ _ ((hu f (mem_insert_self _ _)).mono
      (Set.subset_union_right (s := (U : Set _))))
    rw [coe_insert,Set.insert_union,card_insert_of_notMem hf,Nat.succ_mul]
    omega

theorem LocalBound.shared (h : LocalBound φ p δ) (hp : GateBudget p b) (hi : Independent φ)
    (S : Pool m) (hs : ∀ i, poolCost (slice φ i S) ≤ s) :
    p S ≤ (3*s+2)*b + (5*s + S.toFinset.card)*δ := by
  obtain ⟨T,_,hb,ht⟩ := h.simulate hp hi _ hs
  have hh := h.finish_aux S.toFinset (T := T)
    (fun f hf i => ht i ⟨f,Set.mem_toFinset.mp hf,rfl⟩)
  rw [Set.coe_toFinset] at hh
  have hm := hp.mono (Set.subset_union_left (s := S) (t := T))
  rw [add_mul (5*s)]
  omega

theorem LocalBound.singleton (h : LocalBound φ p δ) (hp : GateBudget p b) (hi : Independent φ)
    (f : BooleanFunction m) (hf : ∀ i, complexity interpretation (single (f ∘ φ i)) ≤ s) :
    p {f} ≤ (3*s+2)*b + (5*s+1)*δ := by
  have hs (i) : poolCost (slice φ i {f}) ≤ s := by
    rw [slice,Set.image_singleton]
    exact (show poolCost {f ∘ φ i} = _ from optimalPrice_singleton (f ∘ φ i)).le.trans (hf i)
  simpa using h.shared hp hi {f} hs

theorem Invariant.shared (h : Invariant φ p) (hp : GateBudget p b) (hi : Independent φ)
    (S : Pool m) (hs : ∀ i, poolCost (slice φ i S) ≤ s) :
    p S ≤ (3*s+2)*b := by simpa using h.local_zero.shared hp hi S hs

theorem Invariant.singleton (h : Invariant φ p) (hp : GateBudget p b) (hi : Independent φ)
    (f : BooleanFunction m) (hf : ∀ i, complexity interpretation (single (f ∘ φ i)) ≤ s) :
    p {f} ≤ (3*s+2)*b := by simpa using h.local_zero.singleton hp hi f hf

end QGCT.Gap.Slices
