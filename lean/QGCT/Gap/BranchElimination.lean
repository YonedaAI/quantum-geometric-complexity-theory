module

public import QGCT.Gap.BranchSplit

/-!
# Gate elimination with independent rounding at each restriction

The two projected costs and the two rounded local demands are
bounded by the cost of any simultaneous computation. This remains
true in the presence of arbitrarily many free exchanges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c N : ℕ} {S T : Pool (n+1)} {A B : State n}

theorem split_seed (n : ℕ) : Split {∅} {inputs (n+1)} 0 := by
  apply Split.zero_pool
  · simpa only [side_empty] using fun a => co_seed a n
  · rintro x ⟨_,hf,h⟩
    exact (mixed_input x hf h).elim
  rintro x ⟨_,hf,h⟩
  exact (mixed_input x hf h.mixed).elim

theorem split_discard (h : T ⊆ S) : Split {S} {T} 0 :=
  Split.zero_pool (fun _ => weighted_discard_run binary (Set.image_mono h))
    (fun _ hu => hu.mono h) (fun _ hu => hu.mono h)

theorem split_exchange (S T : Pool (n+1)) :
    Split ({S}+{T}) ({S ∪ T}+{S ∩ T}) 0 := by
  suffices ∀ P : Test n, Fee P ({S}+{T}) ({S ∪ T}+{S ∩ T}) 0 from
    Split.zero (by simpa only [view_add,view_single] using fun a => co_exchange a S T)
      (this _) (this _)
  intro P
  apply Fee.zero
  simpa only [count_add,count_single] using fun x => mark_square P x S T

theorem split_gate (S : Pool (n+1)) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction (n+1)) (hv : ∀ j, v j ∈ S) :
    Split {S} {insert (applyGate o v) S} (binary o) := by
  cases o with
  | const c =>
    apply Split.zero_pool
    · intro a
      rw [side_add]
      exact bin_free _ c
    · rintro x ⟨f,(rfl | hf),hu⟩
      · exact (hu.1 rfl).elim
      exact ⟨f,hf,hu⟩
    rintro x ⟨f,(rfl | hf),hu⟩
    · exact (hu.1 rfl).elim
    exact ⟨f,hf,hu⟩
  | not =>
    apply Split.zero_pool (fun a => co_neg a (hv 0))
    · rintro x ⟨f,(rfl | hf),hu⟩
      · exact ⟨_,hv 0,mixed_neg hu⟩
      exact ⟨f,hf,hu⟩
    rintro x ⟨f,(rfl | hf),hu⟩
    · exact ⟨_,hv 0,strong_neg hu⟩
    exact ⟨f,hf,hu⟩
  | and => exact split_merge false (hv 0) (hv 1)
  | or => exact split_merge true (hv 0) (hv 1)

theorem split_run (h : Run (binRules (n+1)) A B c) : Split A B c := by
  induction h with
  | refl => exact Split.refl _
  | cons m hm Z _ ih =>
    suffices Split m.take m.give m.cost from (this.right Z).trans ih
    rcases (mem_weightedRules binary _).mp hm with rfl | ⟨S,T,ht,rfl⟩ |
      ⟨S,T,rfl⟩ | ⟨S,o,v,hv,rfl⟩
    · exact split_seed _
    · exact split_discard ht
    · exact split_exchange _ _
    exact split_gate S o v hv

theorem eliminate (S : Pool (n+1)) (N : ℕ) :
    ∃ u v, Fee Mixed (N • {∅}) (N • {S}) u ∧ Fee Strong (N • {∅}) (N • {S}) v ∧
      binCost (side false S) N + binCost (side true S) N + 2*u + v ≤ 2*binCost S N := by
  obtain ⟨_,_,u,v,hl,hr,hu,hv,hc⟩ := split_run (bin_spec S N)
  simp only [view,Multiset.map_nsmul,Multiset.map_singleton,side_empty] at hl hr
  exact ⟨u,v,hu,hv,le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (cost_le hl) (cost_le hr)) _) _) hc⟩

theorem strong_lower {x : BitString n} (h : Has Strong x S) (N : ℕ) :
    binCost (side false S) N + binCost (side true S) N + 3*N ≤ 2*binCost S N := by
  obtain ⟨u,v,hu,hv,hc⟩ := eliminate S N
  obtain ⟨f,hf,he⟩ := h
  have := hu.lower ⟨f,hf,he.mixed⟩
  have := hv.lower ⟨f,hf,he⟩
  omega

def fullDemand (n N : ℕ) := (2^n*N) ⌈/⌉ (2^n-1)

theorem demand_le (hn : 0 < n) {d : ℕ} :
    fullDemand n N ≤ d ↔ 2^n*N ≤ (2^n-1)*d :=
  ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne'))

theorem demand_strict (hn : 0 < n) (hp : 0 < N) : N+1 ≤ fullDemand n N := by
  by_contra! hh
  have he := ((demand_le hn).mp le_rfl).trans (Nat.mul_le_mul_left _
    (show fullDemand n N ≤ N by omega))
  rw [Nat.sub_mul,Nat.one_mul] at he
  have := Nat.mul_pos (Nat.two_pow_pos n) hp
  omega

theorem full_lower (hn : 0 < n) (h : ∀ x, Has Strong x S) (N : ℕ) :
    binCost (side false S) N + binCost (side true S) N + 3*fullDemand n N ≤
      2*binCost S N := by
  obtain ⟨u,v,hu,hv,hc⟩ := eliminate S N
  have hh : ∀ x, Has Mixed x S := by
    intro x
    obtain ⟨f,hf,he⟩ := h x
    exact ⟨f,hf,he.mixed⟩
  have := (demand_le hn).mpr (hu.all_rows hn hh)
  have := (demand_le hn).mpr (hv.all_rows hn h)
  omega

theorem uniform_lower (hn : 0 < n) (h : ∀ x, Has Strong x S) (hp : 0 < N) :
    binCost (side false S) N + binCost (side true S) N + 3*(N+1) ≤ 2*binCost S N := by
  have := full_lower hn h N
  have := demand_strict hn hp
  omega

end QGCT.Gap.Slices.Branch
