module

public import QGCT.Masking.QuerySignalExponential

/-!
# A fixed-order hierarchy with joint arithmetic, geometric and physical measurements
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

variable {δ : ℝ}

theorem comparisons_place (P : Place K) (hb : 0<b)
    (ht : (2:ℝ) * Nat.gcd H.index (degree P) * D n ≤ v^n)
    (he : comparisons v b n f g) : Cycles.measured h s u P D b n f g := by
  rw [Cycles.measured_eq _ _ _ _ _ hb,window_read]
  rintro d _ ⟨hd,_,rfl⟩
  apply he.entry
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)).trans ht

theorem comparison_range (hα : 0<α) (hl : α<1)
    (hr : (r=1 ∧ α+2*δ < 1) ∨ α+δ < 1/(2:ℝ)^r) :
    HiddenRange α r ((2:ℝ)^δ*2^α) := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),add_comm]
  rcases hr with ⟨rfl,hh⟩|hh
  · exact HiddenRange.one hα hl
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hh]))
  exact HiddenRange.general hα hl.le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh)

theorem hierarchy_exact (hα : 0<α) (hl : α<1) (hd : 0<δ)
    (hr : (r=1 ∧ α+2*δ < 1) ∨ α+δ < 1/(2:ℝ)^r)
    (hA : Base A) (hf : BelowFull A) (k : ℕ) :
    let M := pair (complete_markings h s u k) (comparisons ((2:ℝ)^δ) ((2:ℝ)^α))
    DepthClassification α A r M (2^(r+1)≤k) ∧
      (k<2^(r+1) → Everywhere α r M) := by
  rw [complete_markings_eq]
  have hh := comparisons_criterion (comparison_range hα hl hr) hα hl.le le_rfl le_rfl
    (Real.one_lt_rpow (by norm_num) hd) hA hf (by decide : 0<1) k True
  simpa only [true_and,not_le] using hh

theorem hierarchy_place (R : Place K) (hα : 0<α) (hl : α<1) (hd : 0<δ)
    (hr : (r=1 ∧ α+2*δ < 1) ∨ α+δ < 1/(2:ℝ)^r)
    (hA : Base A) (hf : BelowFull A) (ha : 2≤a) (k : ℕ) :
    let M := pair (Cycles.measured h s u R (fun _ => k) a)
      (comparisons ((2:ℝ)^δ) ((2:ℝ)^α))
    let ok := Odd (degree R / Nat.gcd H.index (degree R)) ∧ 2^(r+1)≤k
    DepthClassification α A r M ok ∧ (¬ ok → Everywhere α r M) := by
  rw [Cycles.measured_eq _ _ _ _ _ (by linarith : 0<a),window_read]
  exact comparisons_criterion (comparison_range hα hl hr) hα hl.le ha le_rfl
    (Real.one_lt_rpow (by norm_num) hd) hA hf (Nat.gcd_pos_of_pos_right _ (degree_pos R)) k _

theorem fourth_order (k : ℕ) :
    let M := pair (complete_markings h s u k)
      (comparisons ((2:ℝ)^(1/5:ℝ)) ((2:ℝ)^(1/2:ℝ)))
    DepthClassification (1/2) id 1 M (4≤k) ∧ (k<4 → Everywhere (1/2) 1 M) :=
  hierarchy_exact h s u (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨rfl,by norm_num⟩) (Eventually.of_forall fun _ => le_rfl : Base id) id_below k

end Coherent.Quotients.Fusion

end QGCT.Masking
