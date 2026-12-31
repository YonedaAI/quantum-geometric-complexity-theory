module

public import QGCT.Gap.FoldPrepare

/-!
# A general batch saving from a common preparation

All copies prepare a pool containing the same base. Exchange
successively, converting every intersection from the common base
and retaining the accumulated union. Any free conversion of the
union saves one full conversion cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Folds

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m k q d : ℕ} {S B : Pool n} {P : Fin m → Pool n}

theorem gather (hb : ∀ i, B ⊆ P i) (hk : ∀ i, profileCost d (P i) ≤ k)
    (hf : Run (invariantRules n d) {B} {S} q) (r : ℕ) (hr : r < m) :
    ∃ (T : Pool n) (c : ℕ), B ⊆ T ∧
      (∀ i : Fin m, i.val ≤ r → P i ⊆ T) ∧
      (∀ f ∈ T, ∃ i, f ∈ P i) ∧ c+q ≤ (r+1)*(k+q) ∧
      Run (invariantRules n d) ((r+1) • {∅}) (r • {S} + {T}) c := by
  induction r with
  | zero =>
    let i : Fin m := ⟨0,hr⟩
    refine ⟨P i,profileCost d (P i),hb i,?_,fun _ h => ⟨i,h⟩,?_,?_⟩
    · intro j hj
      rw [show j = i by apply Fin.ext; exact Nat.eq_zero_of_le_zero hj]
    · exact Nat.add_le_add_right (hk i) _ |>.trans (one_mul _).symm.le
    simpa only [zero_smul,one_smul,zero_add] using starting_run d (P i)
  | succ r ih =>
    obtain ⟨T,c,ht,hn,hu,hc,hs⟩ := ih (by omega)
    let i : Fin m := ⟨r+1,hr⟩
    have hsub : B ⊆ T ∩ P i := fun _ h => ⟨ht h,hb i h⟩
    have hh := (visible_run d (discard_run hsub)).trans hf
    have hx := (visible_run d (exchange_run T (P i))).trans (hh.left {T ∪ P i})
    have he := hs.add (starting_run d (P i))
    rw [add_assoc] at he
    refine ⟨T ∪ P i,c + profileCost d (P i) + (0+(0+q)),ht.trans Set.subset_union_left,
      ?_,?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with hl | hl
      · exact (hn j (by omega)).trans Set.subset_union_left
      rw [show j = i by exact Fin.ext hl]
      exact Set.subset_union_right
    · rintro f (hf | hf)
      · exact hu f hf
      exact ⟨i,hf⟩
    · have := hk i
      rw [Nat.succ_mul]
      omega
    have hv := he.trans (hx.left _)
    rw [succ_nsmul ({∅} : Multiset (Pool n)),succ_nsmul ({S} : Multiset (Pool n)),
      add_assoc,add_comm ({S} : Multiset (Pool n))]
    exact hv

theorem saved (hm : 0 < m) (hb : ∀ i, B ⊆ P i) (hk : ∀ i, profileCost d (P i) ≤ k)
    (hf : Run (invariantRules n d) {B} {S} q)
    (hu : Run (invariantRules n d) {⋃ i, P i} {S} 0) :
    invariantCost d S m + q ≤ m*(k+q) := by
  obtain ⟨T,c,_,hl,hr,hc,hs⟩ := gather hb hk hf (m-1) (by omega)
  rw [Nat.sub_add_cancel hm] at hc hs
  have he : T = ⋃ i, P i := Set.Subset.antisymm
    (fun f h => Set.mem_iUnion.mpr (hr f h)) (Set.iUnion_subset fun i => hl i (by omega))
  rw [he] at hs
  have ht : invariantCost d S m ≤ c+0 := by
    apply cost_le
    rw [show m • ({S} : Multiset (Pool n)) = (m-1) • {S} + {S} by
      rw [← succ_nsmul,Nat.sub_add_cancel hm]]
    exact hs.trans (hu.left _)
  omega

end QGCT.Gap.Slices.Folds
