module

public import QGCT.Gap.PeriodLaws

/-!
# All eventual affine recurrences

The integer sequence determines the allowable steps and their
increments. Any eventual recurrence holds from the explicit
cutoff, including one proposed with a free real increment.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Slices.Cut

def Drift (f : ℕ → ℝ) (k : ℕ) (c : ℝ) :=
  ∃ T, ∀ N, T ≤ N → f (N+k) = f N + c

theorem Regular.drift_iff {T k : ℕ} {f : ℕ → ℝ} {c : ℝ} (h : Regular f T) :
    Drift f k c ↔ c = 0 ∧ index f ∣ k := by
  constructor
  · rintro ⟨U,hu⟩
    obtain ⟨d,hd,_,ht⟩ := h.witness
    let a := T+U
    have ha : T ≤ a := by unfold a; omega
    have hb : U ≤ a := by unfold a; omega
    have hg (i : ℕ) : f (a+k*i) = f a + i*c := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.mul_succ,← add_assoc,hu _ (by omega),ih,Nat.cast_succ]
        ring
    have he := hg d
    rw [mul_comm k d,ht.multiple k a ha] at he
    have hz := (mul_eq_zero.mp (show (d:ℝ)*c = 0 by linarith)).resolve_left
      (Nat.cast_pos.mpr hd).ne'
    refine ⟨hz,h.index_iff.mp (h.uniform (U:=U) ?_)⟩
    intro N hn
    rw [hu _ hn,hz,add_zero]
  rintro ⟨rfl,hk⟩
  exact ⟨T,fun N hn => by rw [h.index_iff.mpr hk _ hn,add_zero]⟩

theorem batch_recurrence (F : Family n) (R k : ℕ) (c : ℝ) :
    Drift (fun N => (reserveCost (outputs F) R N:ℝ)) k c ↔
      c = k * maximumPrice (outputs F) ∧ index (excess (outputs F)) ∣ k := by
  rw [← sub_eq_zero,← (excess_regular F).drift_iff]
  unfold Drift excess
  simp only [Polarity.reserve_original,Nat.cast_add,add_mul]
  refine exists_congr fun T => forall_congr' fun N => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

theorem payment_recurrence (F : Family n) (k : ℕ) (c : ℝ) :
    Drift (fun N => (payment (outputs F) N:ℝ)) k c ↔
      c = k * maximumPrice (outputs F) ∧ index (shortfall (outputs F)) ∣ k := by
  rw [eq_comm (a:=c),← sub_eq_zero,← (shortfall_regular F).drift_iff]
  unfold Drift shortfall
  simp only [Nat.cast_add,add_mul]
  refine exists_congr fun T => forall_congr' fun N => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

theorem batch_step (R k : ℕ) (hk : index (excess (outputs F)) ∣ k)
    (hn : onset F.card ≤ N) :
    (reserveCost (outputs F) R (N+k):ℝ) =
      reserveCost (outputs F) R N + k * maximumPrice (outputs F) := by
  have h := (excess_regular F).index_iff.mpr hk _ hn
  rw [excess,excess,Nat.cast_add,add_mul] at h
  rw [Polarity.reserve_original,Polarity.reserve_original]
  linarith

theorem payment_step (k : ℕ) (hk : index (shortfall (outputs F)) ∣ k)
    (hn : onset F.card ≤ N) :
    (payment (outputs F) (N+k):ℝ) =
      payment (outputs F) N + k * maximumPrice (outputs F) := by
  have h := (shortfall_regular F).index_iff.mpr hk _ hn
  rw [shortfall,shortfall,Nat.cast_add,add_mul] at h
  linarith

end QGCT.Gap.Cover.Determinants
