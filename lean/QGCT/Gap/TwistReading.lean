module

public import QGCT.Gap.TwistUnused

/-!
# The excess over the packing pays for every local error

Split the excess among central triangles, row triangles,
link triangles and uncovered side labels. The initial
condition uses the two extra sides at the start.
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

structure Reading (D : Strip k) (N : ℕ) where
  bag : Pairs (Size k)
  covers : Covers D.family N bag

namespace Reading

variable (A : Reading D N)

def surplus (i : Index k) := (D.block i).load A.bag - N

def first := unused A.bag (.inl false) + unused A.bag (.inl true)

def centralFee (i : Fin (k+1)) := A.surplus (central i) + if i = 0 then A.first else 0

def cellFee (p : Cell k) :=
  (∑ j, A.surplus (bridge p j)) + ∑ j, unused A.bag (.inr (p,j))

def rowFee (i : Fin k) := A.surplus (bottom i) + ∑ j, A.cellFee (i,j)

def extra := A.bag.card - N*Fintype.card (Index k)

theorem packed (i : Index k) : (D.block i).load A.bag = N + A.surplus i := by
  have h := A.covers _ (D.included i)
  rw [Face.count] at h
  exact (Nat.add_sub_of_le h).symm

theorem test (i : Extra k) : N ≤ (D.test i).load A.bag := by
  rw [← Face.count]
  exact A.covers _ (D.included_test i)

theorem quota : N*Fintype.card (Index k)+A.extra = A.bag.card :=
  Nat.add_sub_of_le (D.bound.limit A.covers)

theorem surplus_le : (∑ i, A.surplus i) + (∑ j, unused A.bag j) ≤ A.extra := by
  have h := D.account A.bag
  simp only [A.packed,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
  rw [Nat.mul_comm,← A.quota] at h
  omega

theorem split :
    (∑ i, A.centralFee i) + (∑ r, A.rowFee r) ≤ A.extra := by
  have h := A.surplus_le
  have hb : (∑ s : Bool, unused A.bag (.inl s)) = A.first := by
    rw [Fintype.sum_bool,first,add_comm]
  simp only [Index,Spare,Fintype.sum_sum_type,Fintype.sum_prod_type,hb] at h
  simp only [centralFee,rowFee,cellFee,central,bottom,bridge,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  omega

def value (i : Fin (k+1)) :=
  if i = 0 then N else min N (amount A.bag (i,true))

@[simp] theorem beginning : A.value 0 = N := by simp [value]

theorem bounded (i : Fin (k+1)) : A.value i ≤ N := by
  rw [value]
  split <;> omega

def part (a : Arm k) := if a.2 then A.value a.1 else N - A.value a.1

theorem total (a : Arm k) : A.part a + A.part (opposite a) = N := by
  have := A.bounded a.1
  cases ha : a.2 <;> simp [part,opposite,ha] <;> omega

theorem start_le : N ≤ amount A.bag (0,true) + A.first := by
  have h : N ≤ (start k).load A.bag := A.test (.inl ())
  simpa [first,side,unused,start,Face.load,amount,add_assoc] using h

theorem amount_le (a : Arm k) :
    amount A.bag a ≤ A.part a + A.centralFee a.1 := by
  obtain ⟨i,s⟩ := a
  have h : (main i).load A.bag = N + A.surplus (central i) := A.packed (central i)
  have hi : amount A.bag (i,true) + amount A.bag (i,false) ≤ N + A.surplus (central i) :=
    (Nat.le_add_right _ _).trans_eq h
  by_cases he : i = 0
  · subst i
    have := A.start_le
    cases s <;> simp [part,centralFee] <;> omega
  cases s <;> simp [part,value,centralFee,he] <;> omega

end Reading

end Strip

end QGCT.Gap.Cover.Separate.Chain
