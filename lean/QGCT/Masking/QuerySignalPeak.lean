module

public import QGCT.Masking.QuerySignalAlternation

/-!
# Two extreme order–power pairs suffice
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

def peak (V : ℕ → ℝ) (r n : ℕ) := ⌊V n / thresholdFee r⌋₊

def spike (V : ℕ → ℝ) (r : ℕ) : Schedule := fun n d =>
  {c | d=2^(r+1) ∧ c=peak V r n}

theorem peak_cost (hn : 0≤V₀ n) (r : ℕ) :
    (4:ℝ)*peak V₀ r n*2^r ≤ V₀ n := by
  have hh := fee_paid hn (show peak V₀ r n ≤ _ from le_rfl)
  unfold thresholdFee at hh
  push_cast at hh
  rw [pow_succ'] at hh
  linarith only [hh]

theorem spike_below (hr : 2^r ≤ t) (hc : c+1 ∈ entryPanel V₀ n (2*t)) :
    c+1 ≤ peak V₀ r n := by
  apply Nat.le_floor
  rw [le_div_iff₀ (by exact_mod_cast thresholdFee_pos r)]
  have hu : (2:ℝ)*((c+1:ℕ):ℝ)*((2*t:ℕ):ℝ) ≤ V₀ n := hc
  have hx := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr : ((2^r:ℕ):ℝ)≤t)
    (by positivity : 0≤((c+1:ℕ):ℝ))
  unfold thresholdFee
  push_cast at hx hu ⊢
  rw [pow_succ']
  linarith only [hu,hx]

theorem peak_allowance (he : 0≤e n) (r : ℕ) :
    allowance (spike V₀ r) (commonGauge e) r n ≤
      allowance (entryPanel V₀) (commonGauge e) r n := by
  let q := allowance (spike V₀ r) (commonGauge e) r n
  have hq : q ≤ 2^n := allowance_le
  apply Permitted.le _ hq
  intro t ht c hc
  have hh := spike_below ht hc
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : peak V₀ r n ≠ 0)
  have hu : Permitted (spike V₀ r) (commonGauge e) r n q :=
    permitted_allowance (fun _ _ _ => he)
  have hv : 1-e n ≤ (1-(q:ℝ)/2^n)^(j+1) :=
    hu _ le_rfl j ⟨(pow_succ' 2 r).symm,hj.symm⟩
  apply hv.trans
  apply pow_le_pow_of_le_one _ (sub_le_self _ (by positivity)) (by omega)
  rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hq

def TwoReadings (V e : ℕ → ℝ) (r : ℕ) : Magnitude.Tests :=
  fun n f g => Near f g (peak V r n) (2^(r+1)) (e n) ∧
    Near f g 1 (2^(r+1)*paidDepth V r n) (e n)

theorem readings_sight (h : Stronger M (TwoReadings V₀ e r))
    (he : ∀ᶠ n in atTop, e n*2^width α n ≤ 1) : Sight α r M (paidDepth V₀ r) := by
  filter_upwards [h,he] with n hn hh
  exact ⟨by unfold paidDepth;omega,fun _ f g hm => ⟨_,hh,(hn _ _ hm).2⟩⟩

theorem readings_spike (h : Stronger M (TwoReadings V₀ e r)) :
    Stronger M (ReadsAt (spike V₀ r) (commonGauge e)) := by
  filter_upwards [h] with n hn
  rintro f g hm _ _ ⟨rfl,rfl⟩
  exact (hn _ _ hm).1

end Coherent.Quotients.Fusion

end QGCT.Masking
