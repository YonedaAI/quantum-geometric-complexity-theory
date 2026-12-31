module

public import QGCT.Gap.LadderExact
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Scaling of the exact recurrence at powers of two

A batch of m·2^k copies has no rounding loss in any of its k steps.
The normalized coefficients needed for the next step always have
odd difference from 2^k. This forces the exact cost denominator.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

theorem dyadic_coefficients (k : ℕ) :
    ∃ a b : ℕ, a ≤ 2^k ∧ (2^k-a)%2 = 1 ∧ (0 < k → b%2 = 1) ∧
      ∀ m : ℕ, rootCount (m*2^k) k = m*a ∧ pairBudget (m*2^k) k = m*b := by
  induction k with
  | zero => exact ⟨0,0,by decide,by decide,by simp,by simp [rootCount,pairBudget]⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hodd,_,hs⟩ := ih
    let c := 2^k-a
    refine ⟨c,2*b + 2*2^k + c,?_,?_,?_,fun m => ?_⟩
    · unfold c
      rw [pow_succ]
      omega
    · unfold c
      rw [pow_succ]
      omega
    · unfold c
      omega
    have he : m * 2^(k+1) = (2*m)*2^k := by rw [pow_succ]; ring
    have hr : rootCount (m * 2^(k+1)) (k+1) = m*c := by
      rw [he,rootCount,(hs (2*m)).1,← Nat.mul_sub]
      change (2*m*c+1)/2 = m*c
      rw [Nat.mul_assoc]
      omega
    refine ⟨hr,?_⟩
    rw [pairBudget,hr,he,(hs (2*m)).2]
    ring

theorem ladderCost_scale (k m : ℕ) : ladderCost k (m*2^k) = m * ladderCost k (2^k) := by
  obtain ⟨_,b,_,_,_,h⟩ := dyadic_coefficients k
  have he : pairBudget (2^k) k = b := by simpa using (h 1).2
  rw [ladderCost,ladderCost,(h m).2,he]
  ring

theorem ladderCost_odd {k : ℕ} (hk : 0 < k) : Odd (ladderCost k (2^k)) := by
  obtain ⟨_,b,_,_,ho,h⟩ := dyadic_coefficients k
  have he : pairBudget (2^k) k = b := by simpa using (h 1).2
  have hb := ho hk
  rw [Nat.odd_iff,ladderCost,he]
  have hp : 2 ∣ (2^k * (3*k)) := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  omega

theorem ladderCost_coprime (k : ℕ) : Nat.Coprime (2^k) (ladderCost k (2^k)) := by
  by_cases hk : 0 < k
  · exact (ladderCost_odd hk).coprime_two_left.pow_left _
  rw [Nat.eq_zero_of_not_pos hk,pow_zero]
  exact Nat.coprime_one_left _

end QGCT.Gap.Cover
