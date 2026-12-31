module

public import QGCT.Masking.QuerySignalCloud

/-!
# Localizing the lower construction at the measured raw resolution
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

def blockIndex (c w t q : ℕ) := min (Nat.log 2 (q/t) / c) w

def blockMass (c w t q : ℕ) := 2^blockIndex c w t q - 1

theorem blockIndex_enough (hc : 0<c) (ht : 0<t)
    (hj : 0<blockIndex c m t q) : t*2^(c*blockIndex c m t q) ≤ q := by
  have hq : q/t ≠ 0 := by
    intro he
    simp [blockIndex,he] at hj
  rw [mul_comm,← Nat.le_div_iff_mul_le ht]
  apply le_trans _ (Nat.pow_log_le_self 2 hq)
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm,← Nat.le_div_iff_mul_le hc]
  exact min_le_left ..

theorem blockMass_covers (hc : 0<c) (ht : 0<t) (hq : q ≤ 2^n) (hm : n ≤ m*p) :
    q ≤ t*(2*(blockMass c m t q+1))^c + (blockMass c m t q+1)^p := by
  have hh : blockMass c m t q+1 = 2^blockIndex c m t q :=
    Nat.sub_add_cancel (show 0<2^blockIndex c m t q by positivity)
  rw [hh]
  unfold blockIndex
  rcases le_total (Nat.log 2 (q/t)/c) m with hx|hx
  · rw [min_eq_left hx,← pow_succ',← pow_mul]
    apply le_trans _ (Nat.le_add_right ..)
    apply (Nat.lt_mul_div_succ q ht).le.trans
    apply Nat.mul_le_mul_left
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) (q/t)).trans_le
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hc
  rw [min_eq_right hx,← pow_mul]
  exact hq.trans ((Nat.pow_le_pow_right (by decide) hm).trans (Nat.le_add_left ..))

theorem blockMass_fits (ha : Base A) (hc : 0<c) (hγ : 0<γ) (hD : PolynomiallyBounded D)
    (hd : ∀ᶠ n in atTop, 0 < D n) (hq : ∀ n, Q n ≤ 2^n)
    (h : Fits A (fun n => blockMass c (width γ n) (D n) (Q n))) : Fits A Q := by
  obtain ⟨p,_,hp⟩ := wide hγ
  have h₁ := (ha.poly hD).mult (ha.apply h (show PolynomiallyBounded
    (fun x => (2*(x+1))^c) by fun_prop))
  have h₂ := ha.apply h (show PolynomiallyBounded (fun x => (x+1)^p) by fun_prop)
  apply (ha.sum h₁ h₂).weaken
  filter_upwards [hd,hp] with n hn hh
  exact blockMass_covers hc hn (hq _) hh

theorem blockIndex_scaled (hc : 0<c) (hj : 0<blockIndex c m (2*(s+1)*2^(c+l)) q) :
    2*s*2^(c*(blockIndex c m (2*(s+1)*2^(c+l)) q + 1)+l) ≤ q := by
  apply le_trans _ (blockIndex_enough hc (by positivity) hj)
  generalize blockIndex c m (2*(s+1)*2^(c+l)) q = z
  rw [Nat.mul_succ,add_assoc,pow_add,mul_comm (2^(c*z)),← mul_assoc]
  gcongr
  omega

theorem block_width (hα : 0 < α) (hβ : 0 < β) (hl : β < 1) (hc : 0<c) (l : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      c*(width γ n+1) ≤ width α n ∧ width β n+(c*(width γ n+1)+l) ≤ n := by
  have hp : 0<(c:ℝ) := by exact_mod_cast hc
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (div_pos (lt_min hα (sub_pos.mpr hl)) hp)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ((lt_div_iff₀ hp).mp hγ')
  refine ⟨γ,hγ,?_⟩
  filter_upwards [linear_margin (sub_pos.mpr h₁) c,
    linear_margin (sub_pos.mpr h₂) (c+l)] with n hu hv
  have hh := mul_le_mul_of_nonneg_left (width_upper hγ n) hp.le
  constructor
  · apply Nat.le_floor
    push_cast
    linarith only [hu,hh]
  have he : (width β n : ℝ)+(c*((width γ n:ℝ)+1)+l) ≤ n := by
    linarith only [hv,hh,width_upper hβ n]
  exact_mod_cast he

end Coherent.Quotients.Fusion

end QGCT.Masking
