module

public import QGCT.Gap.TwistCover

/-!
# Accounting for all exceptional helper pairs at once

The unassigned sides of the tests are pairwise distinct.
A helper on such a side contributes nothing to the loads of
the packing. Count these occurrences jointly with the loads.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k N : ℕ}

open Lists.Dyadic.Twist

namespace Strip

variable {D : Strip k} {v : Pairs (Size k)} {o : Mode k}

abbrev Spare (k : ℕ) := Bool ⊕ Cell k × Fin 4

def side : Spare k → Fin (Size k) × Fin (Size k)
  | .inl false => (hub k,stop k)
  | .inl true => (arm (0,true),stop k)
  | .inr (p,j) =>
    if j = 0 then (lo p,hub k)
    else if j = 1 then (lo (next p),ltap p)
    else if j = 2 then (hi p,hub k)
    else (htip p,htap p)

theorem free (i : Spare k) : Chain.code (side i).1 (side i).2 = none := by
  rcases i with s|⟨p,j⟩
  · cases s
    · exact (unowned_start k).1
    exact (unowned_start k).2
  fin_cases j
  · exact (unowned p).1
  · exact (unowned p).2.1
  · exact (unowned p).2.2.1
  exact (unowned p).2.2.2

theorem distinct (i : Spare k) : (side i).1 ≠ (side i).2 := by
  rcases i with s|⟨p,j⟩
  · cases s <;> simp [side,hub,stop,arm]
  fin_cases j <;> simp [side,hub,lo,ltap,hi,htip,htap,localAt]

theorem side_unique (i j : Spare k)
    (h : ({(side i).1,(side i).2} : Finset (Fin (Size k))) = {(side j).1,(side j).2}) :
    i = j := by
  rw [pair_eq (distinct i)] at h
  rcases i with s|⟨p,a⟩ <;> rcases j with t|⟨q,b⟩
  · cases s <;> cases t <;> simp_all [side,hub,stop,arm]
  · cases s <;> fin_cases b <;>
      simp [side,hub,stop,arm,lo,ltap,hi,htip,htap,localAt] at h
  · fin_cases a <;> cases t <;>
      simp [side,hub,stop,arm,lo,ltap,hi,htip,htap,localAt] at h
  fin_cases a <;> fin_cases b <;>
    simp [side,hub,lo,ltap,hi,htip,htap,localAt] at h ⊢ <;> grind

def unused (v : Pairs (Size k)) (i : Spare k) := num v (side i).1 (side i).2

theorem account_one (D : Strip k) (P : Pair (Size k)) :
    (∑ i, multiplicity (D.block i).triple {P}) + (∑ j, unused {P} j) ≤ 1 := by
  by_cases he : ∃ j : Spare k, P.val = {(side j).1,(side j).2}
  · obtain ⟨j,hj⟩ := he
    have ht (i : Index k) : ¬ Hit (D.block i).triple P := by
      intro h
      have := (free j).symm.trans ((D.bound.marked i).hit h hj)
      contradiction
    simp only [multiplicity_one,ht,ite_false,sum_const_zero,zero_add,unused,num_single,
      sum_boole,Nat.cast_id]
    exact card_le_one.mpr fun _ hi _ hj => side_unique _ _
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  push Not at he
  simpa only [unused,num_single,he,ite_false,sum_const_zero,add_zero] using D.bound.count_one P

theorem account (D : Strip k) (v : Pairs (Size k)) :
    (∑ i, (D.block i).load v) + (∑ j, unused v j) ≤ v.card := by
  simp only [← Face.count]
  induction v using Multiset.induction_on with
  | empty => simp [unused,num]
  | cons P v ih =>
    rw [← Multiset.singleton_add,Multiset.card_add,Multiset.card_singleton]
    have ht := D.account_one P
    simp only [multiplicity_add,unused,num_add,sum_add_distrib] at ht ih ⊢
    omega

end Strip

end QGCT.Gap.Cover.Separate.Chain
