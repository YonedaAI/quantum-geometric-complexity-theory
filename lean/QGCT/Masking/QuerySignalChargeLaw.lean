module

public import QGCT.Masking.QuerySignalCharge

/-!
# The minimum edit criterion for simultaneous precision and sensitivity budgets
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

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

theorem Budgeted.intersect (h : Budgeted α r N F) (k : Budgeted α r C G)
    (hm : Stronger M N) (hc : Stronger M C) :
    Budgeted α r M (fun n => min (F n) (G n)) := by
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨fun x => D x + B x,by fun_prop,?_⟩
  filter_upwards [hd,hb,hm,hc] with n hn hu hv hw
  intro x hx he f g hg hh
  rcases min_le_iff.mp he with h₁|h₂
  · exact (hn x hx h₁ _ _ hg (hv _ _ hh)).weaken (Nat.le_add_right ..)
  exact (hu x hx h₂ _ _ hg (hw _ _ hh)).weaken (Nat.le_add_left ..)

theorem Budgeted.classify_as {P : Prop} (h : Budgeted α r M F) (ha : Base A)
    (hs : PackingAt α r A M → P) (ht : P → Fits A F) :
    DepthClassification α A r M P :=
  (h.classify ha (ht ∘ hs)).iff ⟨fun hf => hs ((h.entropy ha hf).at_depth ha),ht⟩

def sensitivity (W : Schedule) (E : Gauge) (r : ℕ) (V e : ℕ → ℝ) (n : ℕ) :=
  min (allowance W E r n) (rawError V e n)

theorem minimum_fits (ha : Base A) (hc : Coverage A D)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (he : ∀ᶠ n in atTop, 0≤e n ∧ e n≤1/2)
    (hf : Fits A (sensitivity W E₀ r V₀ e)) :
    Fits A (fun n => min (allowance W E₀ r n + 2^(n/(D n+1)))
      (allowance (entryPanel V₀) (commonGauge e) r n + 2^(n/(D n+1)))) := by
  apply (ha.sum (ha.apply hf (show PolynomiallyBounded
    (fun x => 4*thresholdFee r*(x+1)) by fun_prop)) ((fits_bits ha).mpr hc)).weaken
  filter_upwards [hv,he] with n hn hu
  unfold sensitivity
  rcases le_total (allowance W E₀ r n) (rawError V₀ e n) with hx|hx
  · rw [min_eq_left hx]
    apply (min_le_left ..).trans
    have hp := thresholdFee_pos r
    exact Nat.add_le_add_right ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))) _
  rw [min_eq_right hx]
  exact (min_le_right ..).trans (Nat.add_le_add_right (power_allowance hn hu.1 hu.2) _)

theorem CloudAt.calibrated (h : CloudAt α r) (hα : 0<α) (hl : α<1) (ha : Base A)
    (hw : EvenCap W) (he : NonnegOn W E₀)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e n ∧ e n≤1/2)
    (hm : EditRoom M (rawError V₀ e))
    (hs : Stronger M (ReadsAt (entryPanel V₀) (commonGauge e)))
    (hs' : Sight α r M D) (hc : Coverage A D) :
    DepthClassification α A r (pair (ReadsAt W E₀) M)
      (Fits A (sensitivity W E₀ r V₀ e)) := by
  have hh : Stronger (pair (ReadsAt W E₀) M)
      (pair (ReadsAt (entryPanel V₀) (commonGauge e)) M) :=
    hs.mono fun _ hn _ _ hg => ⟨hn _ _ hg.2,hg.2⟩
  have ht := (hs'.transfer hα hl W E₀).intersect (hs'.transfer hα hl _ _)
    (Eventually.of_forall fun _ _ _ h => h) hh
  exact ht.classify_as ha (h.minimum hα ha hm hw he) (minimum_fits ha hc hv hε)

theorem metered_law (h : CloudAt α r) (hα : 0<α) (hl : α<1) (ha : Base A)
    (hw : EvenCap W) (he : NonnegOn W E₀)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e n ∧ e n*2^width α n ≤ 1)
    (hc : Coverage A (paidDepth V₀ r)) :
    DepthClassification α A r (pair (ReadsAt W E₀) (metered V₀ e))
      (Fits A (sensitivity W E₀ r V₀ e)) := by
  have hp : ∀ᶠ n in atTop, 0<V₀ n := hv.mono fun _ hn =>
    lt_of_lt_of_le (by exact_mod_cast thresholdFee_pos r) hn
  have ht : ∀ᶠ n in atTop, 0≤e n ∧ e n≤1/2 := by
    filter_upwards [hε,width_lower hα 1] with n hn hh
    have hh' : (2:ℝ) ≤ 2^width α n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hh
    exact ⟨hn.1,by linarith only [hn.2,mul_le_mul_of_nonneg_left hh' hn.1]⟩
  exact h.calibrated hα hl ha hw he hv ht (metered_room hp (ht.mono fun _ hn => hn.1))
    (metered_sees ..) (metered_sight _ (hp.mono fun _ hn => hn.le)
      (hε.mono fun _ hn => hn.2)) hc

end Coherent.Quotients.Fusion

end QGCT.Masking
