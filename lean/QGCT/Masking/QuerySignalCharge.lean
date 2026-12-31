module

public import QGCT.Masking.QuerySignalRoom

/-!
# Power amplification at the hierarchy threshold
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

def commonGauge (e : ℕ → ℝ) : Gauge := fun n _ _ => e n

def metered (V e : ℕ → ℝ) : Magnitude.Tests := fun n f g => Tested (V n) (e n) f g

def entryPanel (V : ℕ → ℝ) : Schedule := fun n d => {c | (2:ℝ)*c*d ≤ V n}

def rawError (V e : ℕ → ℝ) (n : ℕ) := ⌊e n*2^n / V n⌋₊

def thresholdFee (r : ℕ) := 2*2^(r+1)

def paidDepth (V : ℕ → ℝ) (r n : ℕ) := min ((n+1)/2) ⌊V n / thresholdFee r⌋₊

theorem thresholdFee_pos (r : ℕ) : 0 < thresholdFee r := by unfold thresholdFee;positivity

theorem metered_room (hv : ∀ᶠ n in atTop, 0<V₀ n) (he : ∀ᶠ n in atTop, 0≤e n) :
    EditRoom (metered V₀ e) (rawError V₀ e) := by
  filter_upwards [hv,he] with n hn hh
  intro f g h
  apply tested_of_edits
  rw [div_le_iff₀ (by positivity),mul_comm,← le_div_iff₀ hn]
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem metered_sees (V e : ℕ → ℝ) :
    Stronger (metered V e) (ReadsAt (entryPanel V) (commonGauge e)) := by
  refine Eventually.of_forall fun n f g hh d c hc xs => ?_
  rw [discrepancy]
  exact hh.entry _ _ hc xs

theorem fee_paid (hv : 0 ≤ v) (hc : c ≤ ⌊v / thresholdFee r⌋₊) :
    (thresholdFee r:ℝ)*c ≤ v := by
  have hp := thresholdFee_pos r
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem metered_sight (r : ℕ) (hv : ∀ᶠ n in atTop, 0≤V₀ n)
    (he : ∀ᶠ n in atTop, e n*2^width α n ≤ 1) :
    Sight α r (metered V₀ e) (paidDepth V₀ r) := by
  filter_upwards [hv,he] with n hn hu
  refine ⟨by unfold paidDepth;omega,fun _ f g h => ⟨e n,hu,fun xs => ?_⟩⟩
  rw [discrepancy]
  apply h.entry
  have hx := fee_paid hn (show paidDepth V₀ r n ≤ _ from min_le_right ..)
  rw [Nat.cast_one,mul_one,Nat.cast_mul,← mul_assoc]
  simpa only [thresholdFee,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hx

theorem power_allowance (hx : (thresholdFee r:ℝ) ≤ V₀ n) (he : 0≤e n) (hh : e n ≤ 1/2) :
    allowance (entryPanel V₀) (commonGauge e) r n ≤
      4*thresholdFee r*(rawError V₀ e n+1) := by
  let q := allowance (entryPanel V₀) (commonGauge e) r n
  have hp := thresholdFee_pos r
  have hp' : 0 < (thresholdFee r:ℝ) := by exact_mod_cast hp
  have hv := hp'.trans_le hx
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero (show ⌊V₀ n / thresholdFee r⌋₊ ≠ 0 from
    (Nat.floor_pos.mpr ((one_le_div hp').mpr hx)).ne')
  have hs : c+1 ∈ entryPanel V₀ n (2 * 2^r) := by
    have hu := fee_paid hv.le hc.ge
    unfold thresholdFee at hu
    rw [pow_succ' 2 r] at hu
    change (2:ℝ)*((c+1:ℕ):ℝ)*((2*2^r:ℕ):ℝ) ≤ _
    push_cast at hu ⊢
    linarith only [hu]
  have hu : Permitted (entryPanel V₀) (commonGauge e) r n q :=
    permitted_allowance (fun _ _ _ => he)
  have hl : (q:ℝ)/2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show q ≤ 2^n from allowance_le)
  have ht := Noise.scaled_bernoulli (by positivity) hl (by linarith only [hh] : e n ≤ 1)
    (hu (2^r) le_rfl c hs)
  have hw := Nat.lt_floor_add_one (V₀ n / thresholdFee r)
  rw [hc,div_lt_iff₀ hp'] at hw
  have hz : V₀ n ≤ 2*(thresholdFee r:ℝ)*(c+1) := by
    push_cast at hw
    nlinarith only [hw,mul_nonneg hp'.le (Nat.cast_nonneg (α:=ℝ) c)]
  have hv' : ((c+1:ℕ):ℝ)*q ≤ 2*(e n*2^n) := by
    have h₁ : ((c+1:ℕ):ℝ)*((q:ℝ)/2^n)*(1/2) ≤ e n :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)) ht
    rw [← mul_div_assoc _ (q:ℝ) (2^n)] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0≤(2:ℝ)^n)
    rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h₂
    linarith only [h₂]
  push_cast at hv'
  have hq : (q:ℝ) ≤ 4*thresholdFee r*(e n*2^n/V₀ n) := by
    rw [← mul_div_assoc,le_div_iff₀ hv]
    nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) q),
      mul_le_mul_of_nonneg_left hv' hp'.le]
  have hr : e n * 2^n / V₀ n ≤ (rawError V₀ e n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  exact_mod_cast hq.trans (mul_le_mul_of_nonneg_left hr (by positivity))

end Coherent.Quotients.Fusion

end QGCT.Masking
