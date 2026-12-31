module

public import QGCT.Catalog.SATLookup

/-!
# A universal quadratic ceiling on the machine cost of a slice

The final step reads the last bit and the appropriate terminal edge
in a prefix tree. No work cells are needed. Every language, even one
without a uniform decider, has this bound separately at each length.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing
open Cslib.ForMathlib.List (listsUpTo mem_listsUpTo length_listsUpTo_lt_pow)

namespace Lookup

variable {r : ℕ} (L : Set (List Bool))

theorem terminal (x : List Bool) (r : ℕ) :
    (visit L r x (min r x.length + 1)).Halted ∧
    (visit L r x (min r x.length + 1)).output = [MultiTapeTM.indicator L (x.take (r+1))] := by
  obtain ⟨hq,hp,ho⟩ := at_prefix L x (min_le_left r x.length) (min_le_right _ _)
  rw [step L hq]
  rcases le_or_gt x.length r with h|h
  · have hs := inputSymbol_eq_none_of_boundary (cfg := visit L r x (min r x.length))
      (Or.inr (by omega))
    rw [hs]
    rw [min_eq_right h] at ho
    simp [transition,answer,node,Action.apply,Cfg.Halted,ho,min_eq_right h,
      List.take_of_length_le (by omega : x.length ≤ r+1)]
  have hs := inputSymbolInner (cfg := visit L r x (min r x.length)) r (by omega) h
  have hz : ¬ (x.take (min r x.length)).length < r := by simp;omega
  rw [hs]
  simp only [transition,node,hz,↓reduceDIte,answer,Action.apply,Cfg.Halted,ho]
  rw [min_eq_left h.le,List.take_succ_eq_append_getElem h]
  simp

theorem local_run (x : List Bool) (r : ℕ) :
    (tree L r).ComputesInTimeAndSpace x [MultiTapeTM.indicator L (x.take (r+1))]
      (min r x.length + 1) 0 := by
  obtain ⟨hh,ho⟩ := terminal L x r
  unfold visit at hh ho
  refine ⟨⟨_,hh,ho⟩,runsInTime_of_halted hh,runsInSpace_of_halted hh ?_⟩
  exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one
    (.ofDeterministic _ _ (min r x.length + 1))).trans_eq (Nat.zero_mul _)

theorem local_slice (m : ℕ) : Slice (tree L (m-1)) L m (max 1 m) 0 := by
  intro x hx
  have h := local_run L x (m-1)
  rw [List.take_of_length_le (by omega : x.length ≤ m-1+1),hx,
    show min (m-1) m + 1 = max 1 m by omega] at h
  exact h

theorem state_bound (r : ℕ) :
    costBits 0 (Node r) (max 1 (r+1)) 0 ≤ r+3 := by
  simp only [costBits,snapshotBitBudget,zero_mul,Nat.zero_min,mul_zero,add_zero,Nat.size_le]
  have := bound r
  rw [show r+3 = (r+1)+2 by omega,pow_add]
  omega

def cap (m : ℕ) := (max 1 m + 2) * max 1 m

theorem universal (m : ℕ) : Cheap L m (cap m) := by
  refine ⟨0,Node (m-1),inferInstance,tree L (m-1),max 1 m,0,local_slice L m,?_⟩
  have he : m-1+3 = max 1 m+2 := by omega
  exact Nat.mul_le_mul_right _ ((state_bound (m-1)).trans_eq he)

end Lookup

end QGCT.Catalog.Split
