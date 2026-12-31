module

public import QGCT.Gap.PeriodReadings

/-!
# Small common decrements for each separate loss

A scale where just the cover is exact need not carry an
exact price. The other optimizer is taken at a known common
scale and rescaled continuously during subtraction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum

structure Controlled (F : Family n) (f : ℕ → ℝ) : Prop
    extends Regular f (onset F.card) where
  common : ∀ d, defect (outputs F) d = 0 → f d = 0
  step : ∀ (N H : ℕ), f N ≤ H → cutoff F.card H < N →
    ∃ d, 0 < d ∧ d ≤ radius F.card ∧ d < N ∧
      defect (outputs F) d = 0 ∧ f (N-d) = f N

theorem excess_control (F : Family n) : Controlled F (excess (outputs F)) := by
  refine ⟨excess_regular F,fun d hd => (excess_zero F 0 d).mpr
    ((defect_exact F d 0).mp hd).1,?_⟩
  intro N H hg ht
  obtain ⟨b,hb,_,he⟩ := small_zero F
  have hz := (shortfall_zero _ _).mpr ((defect_exact F b 0).mp he).2
  have ha := Nat.zero_lt_of_lt ht
  have h : (N:ℝ) * (excess (outputs F) N/N + shortfall (outputs F) b/b) ≤ H := by
    rw [hz,zero_div,add_zero,mul_div_cancel₀ _ (Nat.cast_pos.mpr ha).ne']
    exact hg
  obtain ⟨m,hm,hl,hn,hd,hr,_⟩ := mixed_drop ha hb h ht
  exact ⟨m,hm,hl,hn,hd,hr rfl⟩

theorem shortfall_control (F : Family n) : Controlled F (shortfall (outputs F)) := by
  refine ⟨shortfall_regular F,fun d hd => (shortfall_zero _ _).mpr
    ((defect_exact F d 0).mp hd).2,?_⟩
  intro N H hg ht
  obtain ⟨a,ha,_,he⟩ := small_zero F
  have hz := (excess_zero F 0 a).mpr ((defect_exact F a 0).mp he).1
  have hb := Nat.zero_lt_of_lt ht
  have h : (N:ℝ) * (excess (outputs F) a/a + shortfall (outputs F) N/N) ≤ H := by
    rw [hz,zero_div,zero_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr hb).ne']
    exact hg
  obtain ⟨m,hm,hl,hn,hd,_,hr⟩ := mixed_drop ha hb h ht
  exact ⟨m,hm,hl,hn,hd,hr rfl⟩

theorem defect_control (F : Family n) :
    Controlled F (fun N => (defect (outputs F) N:ℝ)) := by
  refine ⟨defect_regular F,fun _ h => by simp [h],?_⟩
  intro N H hg ht
  obtain ⟨m,hm,hl,hn,hd,hr⟩ := peel (Nat.cast_le.mp hg) ht
  exact ⟨m,hm,hl,hn,hd,congrArg Nat.cast hr⟩

theorem excess_bound (F : Family n) (N : ℕ) :
    excess (outputs F) N ≤ ((8*F.card+26)/27:ℕ) := by
  have hu : 8*F.card ≤ (8*F.card+26)/27*27 := by omega
  have hr : 8*(F.card:ℝ) ≤ ((8*F.card+26)/27:ℕ)* (27:ℝ) := by exact_mod_cast hu
  unfold excess
  linarith [RandomRound.upper F N]

theorem shortfall_bound (F : Family n) (N : ℕ) :
    shortfall (outputs F) N ≤ ((27*F.card+99)/100:ℕ) := by
  have hu : 27*F.card ≤ (27*F.card+99)/100*100 := by omega
  have hr : 27*(F.card:ℝ) ≤ ((27*F.card+99)/100:ℕ)* (100:ℝ) := by exact_mod_cast hu
  have ht : Priority.loss ≤ 27/100 := by
    unfold Priority.loss
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  obtain ⟨p,hp⟩ := Priority.approximate F N
  have he : (p.value (outputs F):ℝ) ≤ payment (outputs F) N := Nat.cast_le.mpr (le_payment p _)
  unfold shortfall
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) F.card)]

end QGCT.Gap.Cover.Determinants
