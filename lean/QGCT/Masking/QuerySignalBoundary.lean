module

public import QGCT.Masking.QuerySignalExact

/-!
# Sharp constant-order cutoff at inverse quotient precision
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

theorem quotient_range (hα : 0<α) (hl : α<1) (hr : r = 1 ∨ α < 1/(2:ℝ)^r) :
    HiddenRange α r ((2:ℝ)^α) := by
  rcases hr with rfl|hr
  · exact HiddenRange.one hα hl
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hl]))
  exact HiddenRange.general hα hl.le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr)

theorem rate_one (hα : 0<α) (hj : 0<j) :
    rate α j ≤ ((2:ℝ)^α)^2 ↔ j=1 := by
  rw [rate,pow_le_pow_iff_right₀ (Real.one_lt_rpow (by norm_num) hα)]
  omega

theorem quotient_paired (P : Place K) (hα : 0<α) (hl : α<1)
    (hr : r = 1 ∨ α < 1/(2:ℝ)^r) (ha : 2≤a) (hL : 2≤L) (hz : 1≤z)
    (hj : 0<j) (k : ℕ) :
    let C := Cycles.measured h s u P (fun _ => k) a
    let T := paired_tests calls j ((2:ℝ)^α) L z
    let ok := (Odd (degree P / Nat.gcd H.index (degree P)) ∧ 2^(r+1) ≤ k) ∧ j=1
    DepthClassification α id r (pair C T) ok ∧
       (¬ ok → Everywhere α r (pair C T)) := by
  have hb := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα
  have he : (2:ℝ)^α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hl
  have hh := place_paired h s u P (quotient_range hα hl hr) hα hl.le ha hb.le he hL hz
    (Eventually.of_forall fun _ => le_rfl : Base id) id_below hj calls_short k
  simpa only [rate_one hα hj,and_iff_left calls_coverage] using hh

theorem exact_example (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : ℕ) [NeZero c] (hα : 0<α) (hl : α<1) (hr : r = 1 ∨ α < 1/(2:ℝ)^r)
    (hL : 2≤L) (hz : 1≤z) :
    ∃ P : Place K, degree P = c ∧ ∀ k j, 0<j →
      let C := Cycles.measured (H := quadratic_step K p c)
        (show 2 ∣ Nat.card (quadratic_step K p c) by rw [step_card])
        (CosetSection.chosen _) (CosetSection.chosen _) P (fun _ => k) 2
      let T := paired_tests calls j ((2:ℝ)^α) L z
      DepthClassification α id r (pair C T) (2^(r+1)≤k ∧ j=1) ∧
        (¬ (2^(r+1)≤k ∧ j=1) → Everywhere α r (pair C T)) := by
  obtain ⟨P,hP⟩ := degree_place_exists K p (NeZero.pos c)
  refine ⟨P,hP,fun k j hj => ?_⟩
  let H := quadratic_step K p c
  let h : 2 ∣ Nat.card H := (step_card K p c).symm ▸ dvd_refl _
  let v := CosetSection.chosen H
  have hh := quotient_paired h v v P hα hl hr le_rfl hL hz hj k
  have hu : Odd (degree P / Nat.gcd H.index (degree P)) := by
    rw [hP,show H.index = c from step_index K p c,Nat.gcd_self,Nat.div_self (NeZero.pos c)]
    exact odd_one
  simpa only [hu,true_and] using hh

end Coherent.Quotients.Fusion

end QGCT.Masking
