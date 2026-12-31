module

public import QGCT.Masking.QuerySignalEndpoint

/-!
# The raw error threshold for polynomially bounded powers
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

def rawAllowance (e : ℕ → ℝ) (n : ℕ) := min ⌊e n*2^n⌋₊ (2^n)

theorem NonnegOn.common (W : Schedule) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    NonnegOn W (commonGauge e) := he.mono fun _ hn _ _ _ => hn

theorem evenCap_window (hw : Free.Window W) : EvenCap W := by
  obtain ⟨D,hD,hd⟩ := hw
  exact ⟨D,hD,hd.mono fun _ hn _ _ _ hc => (hn _ _ hc (Nat.succ_pos _)).1⟩

theorem allowance_raw (he : 0 ≤ e n) (hp : Present W r n) :
    allowance W (commonGauge e) r n ≤ rawAllowance e n := by
  let q := allowance W (commonGauge e) r n
  have hl : q ≤ 2^n := allowance_le
  apply le_min _ hl
  obtain ⟨t,ht,c,hc⟩ := hp
  have hh : 1-e n ≤ (1-(q:ℝ)/2^n)^(c+1) :=
    permitted_allowance (W:=W) (E₀:=commonGauge e) (fun _ _ _ => he) t ht c hc
  have hu : 0 ≤ 1-(q:ℝ)/2^n := by
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hl
  have hv := pow_le_of_le_one hu (sub_le_self _ (by positivity)) (show c+1 ≠ 0 by omega)
  apply Nat.le_floor
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mp (by
    change (q:ℝ)/2^n ≤ e n
    linarith only [hh,hv])

theorem raw_permitted (he : 0 ≤ e n) (hd : ∀ t ≥ 2^r, ∀ c, c+1 ∈ W n (2*t) → c+1 ≤ s) :
    rawAllowance e n / (s+1) ≤ allowance W (commonGauge e) r n := by
  let q := rawAllowance e n / (s+1)
  have hq : q ≤ 2^n := (Nat.div_le_self ..).trans (min_le_right ..)
  apply Permitted.le _ hq
  intro t ht c hc
  have hu : (c+1)*q ≤ ⌊e n*2^n⌋₊ :=
    (Nat.mul_le_mul_right _ ((hd _ ht _ hc).trans (Nat.le_succ _))).trans
      ((Nat.mul_div_le ..).trans (min_le_left ..))
  have hx : (1:ℝ) - e n ≤ 1 + ((c+1:ℕ):ℝ) * (-(q:ℝ)/2^n) := by
    have hw : ((c+1:ℕ):ℝ) * q ≤ e n*2^n := by
      exact (by exact_mod_cast hu : ((c+1:ℕ):ℝ)*q ≤ ⌊e n*2^n⌋₊).trans
        (Nat.floor_le (by positivity))
    rw [neg_div,mul_neg,← mul_div_assoc]
    linarith only [(div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr hw]
  have hh : -2 ≤ -(q:ℝ)/2^n := by
    rw [le_div_iff₀ (by positivity),neg_mul,neg_le_neg_iff]
    have hv : (q:ℝ) ≤ 2^n := by exact_mod_cast hq
    exact hv.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  apply hx.trans
  rw [sub_eq_add_neg,← neg_div]
  exact one_add_mul_le_pow hh _

theorem polynomial_powers (ha : Base A) (hw : Free.Window W)
    (he : ∀ᶠ n in atTop, 0≤e n) :
    Fits A (allowance W (commonGauge e) r) ↔ Fits A (penalty W r) ∧ Fits A (rawAllowance e) := by
  constructor
  · intro h
    refine ⟨h.weaken (Eventually.of_forall fun _ => penalty_le_allowance),?_⟩
    obtain ⟨D,hD,hd⟩ := hw
    apply ((ha.poly (show PolynomiallyBounded (fun n => D n+1) by fun_prop)).mult
      (ha.apply h (show PolynomiallyBounded (fun x => x+1) by fun_prop))).weaken
    filter_upwards [he,hd] with n hn hu
    have hh := raw_permitted (r:=r) (W:=W) hn (fun _ _ _ hc => (hu _ _ hc (Nat.succ_pos _)).2)
    exact (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh 1))
  rintro ⟨hp,hr⟩
  apply (ha.sum hp hr).weaken
  filter_upwards [he] with n hn
  by_cases hx : Present W r n
  · exact (allowance_raw hn hx).trans (Nat.le_add_left ..)
  rw [penalty,ite_eq_right hx]
  exact allowance_le.trans (Nat.le_add_right ..)

end Coherent.Quotients.Fusion

end QGCT.Masking
