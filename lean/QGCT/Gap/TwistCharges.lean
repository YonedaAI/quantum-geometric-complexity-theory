module

public import QGCT.Gap.TwistReading

/-!
# Reading approximate row equations from a cover

The two lower tests and two upper tests give opposite
inequalities. Both use the same charges for the occurrence
of the variable and for the links at this cell.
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

namespace Reading

variable (A : Reading D N)

theorem low (p : Cell k) :
    N ≤ lowSide A.bag p + amount A.bag (opposite (D.pick p)) + A.cellFee p := by
  have hl : (D.low p).load A.bag = N + A.surplus (bridge p 0) := A.packed (bridge p 0)
  have hg : N ≤ (D.lowTest p).load A.bag := A.test (.inr (.inr (p,0)))
  have ht : N ≤ (lowerLast p).load A.bag := A.test (.inr (.inr (p,1)))
  simp only [Strip.low,lowTest,lowerLast,Face.load] at hl hg ht
  rw [num_symm A.bag (arm _) (hub k)] at hg
  simp [cellFee,Fin.sum_univ_succ,unused,side,lowSide,amount]
  omega

theorem high (p : Cell k) :
    highSide A.bag p ≤ amount A.bag (D.pick p) + A.cellFee p := by
  have hl : (D.high p).load A.bag = N + A.surplus (bridge p 2) := A.packed (bridge p 2)
  have hu : (upperSide p).load A.bag = N + A.surplus (bridge p 1) := A.packed (bridge p 1)
  have hg : N ≤ (D.highTest p).load A.bag := A.test (.inr (.inr (p,2)))
  have ht : N ≤ (upperLast p).load A.bag := A.test (.inr (.inr (p,3)))
  simp only [Strip.high,upperSide,highTest,upperLast,Face.load] at hl hu hg ht
  rw [num_symm A.bag (arm _) (hub k)] at hg
  simp [cellFee,Fin.sum_univ_succ,unused,side,highSide,amount]
  omega

theorem below (p : Cell k) : A.part (D.pick p) ≤
    lowSide A.bag p + A.cellFee p + A.centralFee (D.pick p).1 := by
  have h := A.low p
  have := A.total (D.pick p)
  have he := A.amount_le (opposite (D.pick p))
  simp only [opposite] at he this h
  omega

theorem above (p : Cell k) : highSide A.bag p ≤
    A.part (D.pick p) + A.cellFee p + A.centralFee (D.pick p).1 := by
  have := A.high p
  have := A.amount_le (D.pick p)
  omega

theorem row (i : Fin k) :
    Nat.dist (A.part (D.pick (i,0)) + A.part (D.pick (i,1)) + A.part (D.pick (i,2))) N ≤
      A.rowFee i + ∑ j, A.centralFee (D.pick (i,j)).1 := by
  have hl : (lower i).load A.bag = N + A.surplus (bottom i) := A.packed (bottom i)
  have hu : N ≤ (upper i).load A.bag := A.test (.inr (.inl i))
  rw [low_sum] at hl
  rw [high_sum] at hu
  have := A.below (i,0)
  have := A.below (i,1)
  have := A.below (i,2)
  have := A.above (i,0)
  have := A.above (i,1)
  have := A.above (i,2)
  simp [rowFee,Fin.sum_univ_succ,Nat.dist]
  omega


end Reading

namespace Reading

variable (A : Reading (twisted o) N)

theorem at_stage (i : Fin k) :
    Nat.dist (lhs o N A.value i) (rhs A.value i) ≤
      A.rowFee i + 2*A.centralFee i.succ + A.centralFee i.castSucc := by
  have h := A.row i
  have h₁ := A.bounded i.castSucc
  have h₂ := A.bounded i.succ
  cases he : o i <;> simp [Nat.dist,twisted,part,lhs,rhs,digit,he,Fin.sum_univ_succ] at h h₁ h₂ ⊢ <;>
    omega

theorem accumulated : error o N A.value ≤ 3*A.extra := by
  have h := sum_le_sum (s:=univ) fun i _ => A.at_stage i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have h₀ := Fin.sum_univ_succ A.centralFee
  have h₁ := Fin.sum_univ_castSucc A.centralFee
  have := A.split
  unfold error
  omega

theorem divisible (ho : ∀ i, i.val = 0 → o i = false) (he : A.extra = 0) : 2^k ∣ N := by
  have hz : ∑ i, excess o N A.value i = 0 := by
    rw [mismatch_count]
    exact Nat.eq_zero_of_le_zero (A.accumulated.trans_eq (by rw [he,Nat.mul_zero]))
  have hw (i : Places k) : excess o N A.value i = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=excess o N A.value) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hz)
  have ht := balance o N A.value A.beginning
  simp only [sumBits,hw,mul_zero,sum_const_zero,add_zero] at ht
  apply (coprime o ho).dvd_of_dvd_mul_right
  exact ⟨A.value (Fin.last _),by rw [ht,mul_add,mul_one]⟩

theorem large {mode : Mode (Steps r)} (h : Hard r mode) (hb : 0 < N) (hl : N ≤ 2^r)
    (B : Reading (twisted mode) N) : r < 3*B.extra :=
  (h.bound N hb hl _ B.beginning (B.bounded _)).trans_le B.accumulated

end Reading

end Strip

end QGCT.Gap.Cover.Separate.Chain
