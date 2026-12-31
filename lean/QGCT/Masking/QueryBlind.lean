module

public import QGCT.Masking.QueryFamily

/-!
# A concrete lower bound for distinguishing high circuit cost

When the sphere of m edits contains twice as many tables as the
entire low-cost class, a panel covering every expensive table on the
sphere has budget at least 2ⁿ/(16m). This also gives one competitor
that defeats every member of any smaller panel.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise
open scoped Classical

namespace Coherent

variable {n m s b k : ℕ} {I : Type*} [Fintype I]

theorem blocks_choose {q N : ℕ} (hq : 0 < q) (h : q*m ≤ N) : q^m ≤ N.choose m := by
  induction m generalizing N with
  | zero => simp
  | succ m ih =>
    cases N with
    | zero =>
      have : 0 < q*(m+1) := by positivity
      omega
    | succ N =>
      have hm : q*m ≤ N := by rw [Nat.mul_succ] at h; omega
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
      rw [← Nat.add_one_mul_choose_eq,pow_succ',mul_right_comm]
      exact Nat.mul_le_mul h (ih hm)

theorem Panel.blind (P : Panel n I) (g : BooleanFunction n) (C : Set (BooleanFunction n))
    (hc : C.ncard ≤ 2^k) (hk : k < b*m) (hb : 2^b*m ≤ 2^n)
    (hP : 16*m*P.budget < 2^n) :
    ∃ f, edits f g = m ∧ f ∉ C ∧ ∀ i,
      |(P.test i).accept g - (P.test i).accept f| < P.gap i := by
  have hl : 2^(k+1) ≤ (2^n).choose m := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
    rw [pow_mul]
    exact blocks_choose (by positivity) hb
  have hu : 2*C.ncard ≤ (2^n).choose m := by
    rw [pow_succ'] at hl
    exact (Nat.mul_le_mul_left 2 hc).trans hl
  by_contra! h
  apply hP.not_ge
  apply P.half (g := g) (by by_contra! hm; simp [Nat.eq_zero_of_le_zero hm] at hk)
    ((by positivity : 0 < 2^(k+1)).trans_le hl) hu
  exact fun f hf hg => h f hf hg

theorem Panel.blind_size (P : Panel n I) (g : BooleanFunction n)
    (hk : circuitBits n s < b*m) (hb : 2^b*m ≤ 2^n)
    (hP : 16*m*P.budget < 2^n) :
    ∃ f, edits f g = m ∧ s < size f ∧ ∀ i,
      |(P.test i).accept g - (P.test i).accept f| < P.gap i := by
  have hc : {f : BooleanFunction n | Moments.Small s f}.ncard ≤ 2^circuitBits n s := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact small_card n s
  obtain ⟨f,hf,hh,hi⟩ := P.blind g _ hc hk hb hP
  exact ⟨f,hf,lt_of_not_ge hh,hi⟩

theorem Panel.blind_price (P : Panel n I) (g : BooleanFunction n)
    (hk : classExponent n s < b*m) (hb : 2^b*m ≤ 2^n)
    (hP : 16*m*P.budget < 2^n) :
    ∃ f, edits f g = m ∧ (s:ℝ) < maximumPrice {f} ∧ s < size f ∧ ∀ i,
      |(P.test i).accept g - (P.test i).accept f| < P.gap i := by
  have hc : {f : BooleanFunction n | Cheap s f}.ncard ≤ 2^classExponent n s := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card n s
  obtain ⟨f,hf,hh,hi⟩ := P.blind g _ hc hk hb hP
  have hu : (s:ℝ) < maximumPrice {f} := lt_of_not_ge hh
  exact ⟨f,hf,hu,Nat.cast_lt (α := ℝ) |>.mp (hu.trans_le (maximum_complexity _)),hi⟩

end Coherent

end QGCT.Masking
