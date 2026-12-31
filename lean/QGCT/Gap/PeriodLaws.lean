module

public import QGCT.Gap.PeriodCurves
public import QGCT.Gap.PeriodIndex

/-!
# Separate least eventual periods of both finite optima

The period of their difference is the least common multiple.
Each least period divides all exact scales on its side, and
all sufficiently large multiples are exact.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum Slices.Cut

def excess (S : Pool n) (N : ℕ) : ℝ := batchCost S N - N * maximumPrice S
def shortfall (S : Pool n) (N : ℕ) : ℝ := N * maximumPrice S - payment S N

theorem excess_zero (F : Family n) (R N : ℕ) :
    excess (outputs F) N = 0 ↔ ExactAt (outputs F) R N := by
  rw [excess,sub_eq_zero,ExactAt,Polarity.reserve_original]

theorem shortfall_zero (S : Pool n) (N : ℕ) :
    shortfall S N = 0 ↔ Budgets S N := by
  rw [shortfall,sub_eq_zero,payment_exact,eq_comm]

theorem excess_regular (F : Family n) : Regular (excess (outputs F)) (onset F.card) := by
  constructor
  · have h := batchCost_upper (outputs F) 0
    rw [zero_mul] at h
    simp [excess,Nat.eq_zero_of_le_zero h]
  · exact fun N => sub_nonneg.mpr ((bounded_overhead (outputs F)).choose_spec N).1
  · intro a b
    have hu : (batchCost (outputs F) (a+b):ℝ) ≤
        batchCost (outputs F) a + batchCost (outputs F) b := by
      exact_mod_cast batchCost_subadd (outputs F) a b
    unfold excess
    rw [Nat.cast_add,add_mul]
    linarith
  obtain ⟨d,hd,_,he,_,ht⟩ := eventual F
  refine ⟨d,hd,(excess_zero F 0 d).mpr (he 0),?_⟩
  intro N hn
  have hu := (ht N hn).1 0
  have hz := he 0
  simp only [ExactAt,Polarity.reserve_original] at hu hz
  unfold excess
  rw [hu,Nat.cast_add,Nat.cast_add,hz,add_mul]
  ring

theorem shortfall_regular (F : Family n) : Regular (shortfall (outputs F)) (onset F.card) := by
  constructor
  · exact (shortfall_zero _ _).mpr (price_zero _)
  · exact fun N => sub_nonneg.mpr (payment_bound _ _)
  · intro a b
    have hu : (payment (outputs F) a:ℝ) + payment (outputs F) b ≤
        payment (outputs F) (a+b) := by exact_mod_cast payment_superadd (outputs F) a b
    unfold shortfall
    rw [Nat.cast_add,add_mul]
    linarith
  obtain ⟨d,hd,_,_,he,ht⟩ := eventual F
  refine ⟨d,hd,(shortfall_zero _ _).mpr he,?_⟩
  intro N hn
  unfold shortfall
  rw [(ht N hn).2,Nat.cast_add,Nat.cast_add,(payment_exact _ _).mp he,add_mul]
  ring

theorem defect_cast (S : Pool n) :
    (fun N => (defect S N:ℝ)) = fun N => excess S N + shortfall S N := by
  funext N
  rw [defect,Nat.cast_sub (payment_le S N),excess,shortfall]
  ring

theorem defect_regular (F : Family n) :
    Regular (fun N => (defect (outputs F) N:ℝ)) (onset F.card) := by
  rw [defect_cast]
  exact (excess_regular F).add (shortfall_regular F)

theorem defect_index (F : Family n) :
    index (fun N => (defect (outputs F) N:ℝ)) =
      Nat.lcm (index (excess (outputs F))) (index (shortfall (outputs F))) := by
  rw [defect_cast]
  exact (excess_regular F).index_add (shortfall_regular F)

theorem index_bound (F : Family n) :
    (Nat.lcm (index (excess (outputs F))) (index (shortfall (outputs F))))^2 ≤ 3^F.card := by
  obtain ⟨d,hd,hb,hz⟩ := small_zero F
  rw [← defect_index,pow_two]
  exact Nat.le_sqrt.mp ((Nat.le_of_dvd hd
    ((defect_regular F).index_dvd (by simp [hz]))).trans hb)

theorem batch_exact_iff (R : ℕ) (hn : onset F.card ≤ N) :
    ExactAt (outputs F) R N ↔ index (excess (outputs F)) ∣ N :=
  (excess_zero F R N).symm.trans ((excess_regular F).zero_iff hn)

theorem budget_exact_iff (hn : onset F.card ≤ N) :
    Budgets (outputs F) N ↔ index (shortfall (outputs F)) ∣ N :=
  (shortfall_zero _ _).symm.trans ((shortfall_regular F).zero_iff hn)

theorem defect_period_iff (F : Family n) (k : ℕ) :
    (∃ T, ∀ N, T ≤ N → defect (outputs F) (N+k) = defect (outputs F) N) ↔
      index (excess (outputs F)) ∣ k ∧ index (shortfall (outputs F)) ∣ k := by
  rw [← Nat.lcm_dvd_iff,← defect_index,← (defect_regular F).index_iff]
  constructor
  · rintro ⟨T,h⟩
    apply (defect_regular F).uniform (U:=T)
    exact fun N hn => congrArg Nat.cast (h N hn)
  exact fun h => ⟨onset F.card,fun N hn => Nat.cast_injective (R:=ℝ) (h N hn)⟩

end QGCT.Gap.Cover.Determinants
