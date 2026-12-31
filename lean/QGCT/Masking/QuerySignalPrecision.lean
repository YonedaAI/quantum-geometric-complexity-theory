module

public import QGCT.Masking.QuerySignalCoarse

/-!
# The arithmetic precision threshold, including the inverse-table endpoint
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

theorem place_tolerance (R : Place K) (ha : 0<a) (hd : PolynomiallyBounded D) :
    EditTolerance a (Cycles.measured h s u R D a) := by
  rw [Cycles.measured_eq _ _ _ _ _ ha,window_read]
  exact window_tolerance ha hd _ _

theorem comparison_precision (R : Place K) (hα : 0<α) (hl : α<1) (hd : 0<δ)
    (hr : (r=1 ∧ α+2*δ < 1) ∨ α+δ < 1/(2:ℝ)^r)
    (hA : Base A) (hf : BelowFull A) (ha : 0<a) (k : ℕ) :
    let M := pair (Cycles.measured h s u R (fun _ => k) a)
      (comparisons ((2:ℝ)^δ) ((2:ℝ)^α))
    let ok := 2≤a ∧ Odd (degree R / Nat.gcd H.index (degree R)) ∧ 2^(r+1)≤k
    DepthClassification α A r M ok ∧ (¬ ok → Everywhere α r M) := by
  rcases lt_or_ge a 2 with he|he
  · have hx : α+δ < 1 := by
      rcases hr with ⟨_,hu⟩|hu
      · linarith only [hu,hd]
      apply hu.trans_le
      rw [div_le_iff₀ (by positivity),one_mul]
      exact one_le_pow₀ (by norm_num)
    have hv : (2:ℝ)^δ * 2^α < 2 := by
      rw [mul_comm,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hx
    have ht := (place_tolerance h s u R ha (show PolynomiallyBounded (fun _ => k)
      by fun_prop)).pair (comparison_tolerance (by positivity : 0<(2:ℝ)^α)
        (by positivity : 0<(2:ℝ)^δ))
    obtain ⟨hh,hg⟩ := ht.failure hα hl.le (by positivity) (max_lt he hv) hA hf r
    exact ⟨hh.iff (iff_of_false id fun hx => he.not_ge hx.1),fun _ => hg⟩
  simpa only [he,true_and] using hierarchy_place h s u R hα hl hd hr hA hf he k

theorem paired_precision (R : Place K) (hr : HiddenRange α r b)
    (hα : 0<α) (hl : α≤1) (ha : 0<a) (hb : 1≤b) (he : b<2)
    (hL : 2≤L) (hz : 1≤z) (hA : Base A) (hf : BelowFull A)
    (hj : 0<j) (hd : Short D) (k : ℕ) :
    let C := Cycles.measured h s u R (fun _ => k) a
    let T := paired_tests D j b L z
    let ok := 2≤a ∧ (Odd (degree R / Nat.gcd H.index (degree R)) ∧ 2^(r+1)≤k) ∧ rate α j ≤ b^2
    DepthClassification α A r (pair C T) (ok ∧ Coverage A D) ∧
       (¬ ok → Everywhere α r (pair C T)) := by
  rcases lt_or_ge a 2 with hu|hu
  · have ht := (place_tolerance h s u R ha (show PolynomiallyBounded (fun _ => k)
      by fun_prop)).pair (EditTolerance.paired (zero_lt_one.trans_le hb) he hL hz hd j)
    obtain ⟨hh,hg⟩ := ht.failure hα hl (by positivity) (max_lt hu he) hA hf r
    exact ⟨hh.iff (iff_of_false id fun hx => hu.not_ge hx.1.1),fun _ => hg⟩
  simpa only [hu,true_and,and_assoc] using place_paired h s u R hr hα hl hu hb he hL hz hA hf hj hd k

end Coherent.Quotients.Fusion

end QGCT.Masking
