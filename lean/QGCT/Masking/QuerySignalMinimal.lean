module

public import QGCT.Masking.QuerySignalExtremes

/-!
# The sharp threshold for every measurement family between the two panels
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

def Bracketed (M : Magnitude.Tests) (V e : ℕ → ℝ) (r : ℕ) :=
  Stronger (metered V (fun n => e n/2)) M ∧ Stronger M (extremes V e r)

theorem extremes_bracket (hv : ∀ᶠ n in atTop, 0≤V₀ n) (e : ℕ → ℝ) (r : ℕ) :
    Bracketed (extremes V₀ e r) V₀ e r :=
  ⟨metered_extremes hv e r,Eventually.of_forall fun _ _ _ h => h⟩

theorem raw_half (V₀ e : ℕ → ℝ) (n : ℕ) :
    rawError V₀ e n ≤ 2*(rawError V₀ (fun n => e n/2) n+1) := by
  have hh : e n/2*2^n/V₀ n < (rawError V₀ (fun n => e n/2) n:ℝ)+1 :=
    Nat.lt_floor_add_one _
  apply Nat.floor_le_of_le
  push_cast
  have hx : e n * 2^n / V₀ n = 2*(e n/2 * 2^n/V₀ n) := by ring
  rw [hx]
  exact mul_le_mul_of_nonneg_left hh.le (by norm_num)

theorem Bracketed.minimum (h : Bracketed M V₀ e r) (hc : CloudAt α r)
    (hα : 0<α) (ha : Base A) (hv : ∀ᶠ n in atTop, 0<V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e n)
    (hw : EvenCap W) (he : NonnegOn W E₀)
    (hp : PackingAt α r A (pair (ReadsAt W E₀) M)) :
    Fits A (sensitivity W E₀ r V₀ e) := by
  have hh : EditRoom M (rawError V₀ (fun n => e n/2)) := by
    filter_upwards [h.1,metered_room hv (hε.mono fun _ hn => div_nonneg hn (by norm_num : (0:ℝ)≤2))] with n hn hu
    exact fun f g hx => hn _ _ (hu _ _ hx)
  have ht := hc.minimum hα ha hh hw he hp
  apply (ha.apply ht (show PolynomiallyBounded (fun x => 2*(x+1)) by fun_prop)).weaken
  filter_upwards with n
  unfold sensitivity
  have hx := raw_half V₀ e n
  omega

theorem minimal_law (h : Bracketed M V₀ e r) (hc : CloudAt α r)
    (hα : 0<α) (hl : α<1) (ha : Base A) (hw : EvenCap W) (he : NonnegOn W E₀)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e n ∧ e n*2^width α n ≤ 1)
    (hd : Coverage A (paidDepth V₀ r)) :
    DepthClassification α A r (pair (ReadsAt W E₀) M) (Fits A (sensitivity W E₀ r V₀ e)) := by
  have hp : ∀ᶠ n in atTop, 0<V₀ n := hv.mono fun _ hn =>
    lt_of_lt_of_le (by exact_mod_cast thresholdFee_pos r) hn
  have ht : ∀ᶠ n in atTop, 0≤e n ∧ e n≤1/2 := by
    filter_upwards [hε,width_lower hα 1] with n hn hh
    have hh' : (2:ℝ) ≤ 2^width α n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hh
    exact ⟨hn.1,by linarith only [hn.2,mul_le_mul_of_nonneg_left hh' hn.1]⟩
  have hs : Stronger M (TwoReadings V₀ e r) := by
    filter_upwards [h.2,extremes_see V₀ e r] with n hn hu
    exact fun _ _ hh => hu _ _ (hn _ _ hh)
  have hh : Stronger (pair (ReadsAt W E₀) M) (pair (ReadsAt (spike V₀ r) (commonGauge e)) M) :=
    (readings_spike hs).mono fun _ hn _ _ hg => ⟨hn _ _ hg.2,hg.2⟩
  have hu := readings_sight hs (hε.mono fun _ hn => hn.2)
  have hx := (hu.transfer hα hl W E₀).intersect (hu.transfer hα hl _ _)
    (Eventually.of_forall fun _ _ _ h => h) hh
  apply hx.classify_as ha (h.minimum hc hα ha hp (ht.mono fun _ hn => hn.1) hw he)
  intro hf
  apply (minimum_fits ha hd hv ht hf).weaken
  filter_upwards [ht] with n hn
  exact min_le_min le_rfl (Nat.add_le_add_right (peak_allowance hn.1 r) _)

end Coherent.Quotients.Fusion

end QGCT.Masking
