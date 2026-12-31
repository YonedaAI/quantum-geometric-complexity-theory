module

public import QGCT.Gap.PeriodCommon
public import QGCT.Gap.PeriodSplit
public import QGCT.Gap.TwistApproximation

/-!
# Finite budget optima and the two-sided defect

The integer price and integer batch objectives bound the
same fractional number. Their difference is a nonnegative
subadditive function of the scale.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum

def payment (S : Pool n) (N : ℕ) :=
  Nat.findGreatest (fun k => ∃ p : SubmodPrice n N, p.value S = k)
    ((optimalPrice n).value S * N)

theorem payment_attained (S : Pool n) (N : ℕ) :
    ∃ p : SubmodPrice n N, p.value S = payment S N := by
  let p : SubmodPrice n N :=
    ⟨fun _ => 0,fun _ _ _ => le_rfl,rfl,fun _ _ => le_rfl,fun _ _ _ _ => by simp⟩
  unfold payment
  apply Nat.findGreatest_spec (P:=fun k => ∃ p : SubmodPrice n N, p.value S = k)
    (Nat.zero_le ((optimalPrice n).value S * N))
  exact ⟨p,rfl⟩

theorem le_payment (p : SubmodPrice n N) (S : Pool n) :
    p.value S ≤ payment S N := Nat.le_findGreatest (p.value_le S) ⟨p,rfl⟩

theorem payment_superadd (S : Pool n) (m N : ℕ) :
    payment S m + payment S N ≤ payment S (m+N) := by
  obtain ⟨p,hp⟩ := payment_attained S m
  obtain ⟨q,hq⟩ := payment_attained S N
  rw [← hp,← hq]
  exact le_payment (combine p q) S

theorem payment_bound (S : Pool n) (N : ℕ) :
    (payment S N:ℝ) ≤ N * maximumPrice S := by
  obtain ⟨p,hp⟩ := payment_attained S N
  rw [← hp]
  rcases N.eq_zero_or_pos with rfl|hN
  · have hs := p.value_le S
    rw [mul_zero] at hs
    simp [Nat.eq_zero_of_le_zero hs]
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp (price_le_maximum p hN S)

theorem payment_exact (S : Pool n) (N : ℕ) :
    Budgets S N ↔ (payment S N:ℝ) = N * maximumPrice S := by
  constructor
  · rintro ⟨p,hp⟩
    exact le_antisymm (payment_bound S N) (hp.symm.trans_le (Nat.cast_le.mpr (le_payment p S)))
  intro h
  obtain ⟨p,hp⟩ := payment_attained S N
  exact ⟨p,by rw [hp,h]⟩

theorem payment_le (S : Pool n) (N : ℕ) : payment S N ≤ batchCost S N :=
  Nat.cast_le (α:=ℝ) |>.mp ((payment_bound S N).trans
    ((bounded_overhead S).choose_spec N).1)

def defect (S : Pool n) (N : ℕ) := batchCost S N - payment S N

theorem defect_spec (S : Pool n) (N : ℕ) :
    defect S N + payment S N = batchCost S N :=
  Nat.sub_add_cancel (payment_le S N)

theorem defect_zero (S : Pool n) : defect S 0 = 0 := by
  have h := batchCost_upper S 0
  unfold defect
  rw [zero_mul] at h
  omega

theorem defect_subadd (S : Pool n) (m N : ℕ) :
    defect S (m+N) ≤ defect S m + defect S N := by
  have := batchCost_subadd S m N
  have := payment_superadd S m N
  have := defect_spec S m
  have := defect_spec S N
  have := defect_spec S (m+N)
  omega

theorem defect_exact (F : Family n) (N R : ℕ) :
    defect (outputs F) N = 0 ↔ ExactAt (outputs F) R N ∧ Budgets (outputs F) N := by
  rw [ExactAt,Polarity.reserve_original,payment_exact]
  have h := defect_spec (outputs F) N
  constructor
  · intro he
    have ht : batchCost (outputs F) N = payment (outputs F) N := by omega
    have hm := ((bounded_overhead (outputs F)).choose_spec N).1
    rw [ht] at hm
    rw [ht]
    have := le_antisymm (payment_bound _ _) hm
    exact ⟨this,this⟩
  rintro ⟨he,hp⟩
  have hs := Nat.cast_injective (R:=ℝ) (he.trans hp.symm)
  omega

theorem defect_bound (F : Family n) (N : ℕ) :
    defect (outputs F) N ≤ (57*F.card)/100 := by
  obtain ⟨p,_,hp⟩ := Priority.joint F N
  have hu := hp 0
  rw [Polarity.reserve_original,← defect_spec,Nat.cast_add] at hu
  have hl : Priority.loss + 8/27 ≤ 57/100 := by
    unfold Priority.loss
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have he : (p.value (outputs F):ℝ) ≤ payment (outputs F) N := Nat.cast_le.mpr (le_payment p _)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
  have hs : (defect (outputs F) N:ℝ)*100 ≤ 57*F.card := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) F.card)]
  exact_mod_cast hs

end QGCT.Gap.Cover.Determinants
