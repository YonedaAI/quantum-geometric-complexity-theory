module

public import QGCT.Masking.QuerySignalRaw

/-!
# Thresholds for joint exact observations and variable precision windows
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

variable {e : ℕ → ℝ} {δ : ℝ}

theorem window_cap (hd : PolynomiallyBounded D) (c : ℕ) (P : Prop) :
    Free.Window (window D c P) := by
  refine ⟨fun n => D n + c,by fun_prop,Eventually.of_forall ?_⟩
  rintro n d _ ⟨hu,_,rfl⟩ _
  exact ⟨hu.trans (Nat.le_add_right ..),Nat.le_add_left ..⟩

theorem fixed_penalty (hA : Base A) (hf : BelowFull A) (hc : 0<c) (k r : ℕ) (P : Prop) :
    Fits A (penalty (window (fun _ => k) c P) r) ↔ P ∧ 2^(r+1)≤k := by
  by_cases hp : P ∧ 2^(r+1)≤k
  · refine iff_of_true ?_ hp
    apply (hA.poly (show PolynomiallyBounded (fun _ => 0) by fun_prop)).weaken
    exact Eventually.of_forall fun n => by simp [penalty,window_status hc,hp]
  refine iff_of_false ?_ hp
  intro hh
  apply hf
  apply hh.weaken
  exact Eventually.of_forall fun n => by rw [penalty,ite_eq_right (mt (window_status hc n k r P).mp hp)]

theorem precision_law (hα : 0<α) (hl : α<1) (hr : r≤1) (hA : Base A)
    (hw : Free.Window W) (he : ∀ᶠ n in atTop, 0≤e n) (hv : 1<v) (hb : (2:ℝ)^α ≤ b) :
    DepthClassification α A r (pair (ReadsAt W (commonGauge e)) (comparisons v b))
      (2≤v*b ∨ Fits A (penalty W r) ∧ Fits A (rawAllowance e)) :=
  (shallow_law hα hl hr hA (evenCap_window hw) (NonnegOn.common _ he) hv hb).iff
    (or_congr Iff.rfl (polynomial_powers hA hw he))

theorem geometric_read (W : Schedule) (a : ℝ) :
    ReadsAt W (commonGauge (fun n => 1/a^n)) = Mixed.Reads W a := by
  funext n f g
  apply propext
  simp only [ReadsAt,commonGauge,Near,discrepancy,Mixed.Reads]

theorem complete_endpoint (hα : 0<α) (hl : α<1) (hr : r≤1) (hA : Base A)
    (hf : BelowFull A) (hv : 1<v) (hb : (2:ℝ)^α ≤ b) (k : ℕ) :
    let M := pair (complete_markings h s u k) (comparisons v b)
    DepthClassification α A r M (2≤v*b ∨ 2^(r+1)≤k) ∧
      (v*b<2 → k<2^(r+1) → Everywhere α r M) := by
  rw [complete_markings_eq]
  have hw := window_cap (show PolynomiallyBounded (fun _ => k) by fun_prop) 1 True
  have he : Fits A (rawAllowance (fun n => 1/2^n)) := by
    apply (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop)).weaken
    exact Eventually.of_forall fun _ => (min_le_left ..).trans (by simp)
  constructor
  · have ht := precision_law (e := fun n => 1/2^n) hα hl hr hA hw
      (Eventually.of_forall fun _ => by positivity) hv hb
    rw [geometric_read] at ht
    exact ht.iff (or_congr Iff.rfl (by rw [fixed_penalty hA hf (by decide : 0<1)]
                                       simp only [true_and,he,and_true]))
  intro hlt hk
  have hh : CloudAt α r := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact dense_cloud_zero hα hl
    exact dense_cloud_one hα hl
  have hp : 0<b := lt_of_lt_of_le (by positivity) hb
  apply (hh.hidden hα hlt).everywhere (comparison_tolerance hp (zero_lt_one.trans hv))
    (by norm_num) (by positivity)
  exact Eventually.of_forall fun n => mt (window_status (by decide : 0<1) n k r True).mp
    (fun h => hk.not_ge h.2)

end Coherent.Quotients.Fusion

end QGCT.Masking
