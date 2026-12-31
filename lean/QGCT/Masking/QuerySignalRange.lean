module

public import QGCT.Masking.QuerySignalRates

/-!
# Sparse low-order collisions at exponentially small relative error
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

def HiddenRange (α : ℝ) (r : ℕ) (b : ℝ) :=
  ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ b < (2:ℝ)^β ∧
    ∀ᶠ n in atTop, Hidden n (width α n) r (width β n) (width γ n)

theorem between_rates (h : δ < γ) (hb : b < (2:ℝ)^γ) :
    ∃ β : ℝ, δ < β ∧ β < γ ∧ b < (2:ℝ)^β := by
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hb
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  have hp : 0 < x := lt_trans (by positivity) h₂
  refine ⟨Real.logb 2 x,(Real.lt_logb_iff_rpow_lt (by norm_num) hp).mpr h₂,
    (Real.logb_lt_iff_lt_rpow (by norm_num) hp).mpr hx',?_⟩
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hp]

theorem HiddenRange.general (hα : 0<α) (hl : α≤1) (hb : b < (2:ℝ)^(1/(2:ℝ)^r)) :
    HiddenRange α r b := by
  obtain ⟨β,hβ,hβ',hb'⟩ := between_rates (by positivity : 0 < 1/(2:ℝ)^r) hb
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (sub_pos.mpr hβ')
  exact ⟨β,γ,hβ,hγ,hb',general_rates hα hl hβ hγ (by linarith only [hγ'])⟩

theorem HiddenRange.one (hα : 0<α) (hl : α<1) (hb : b < (2:ℝ)^((1+α)/2)) :
    HiddenRange α 1 b := by
  obtain ⟨β,hβ,hβ',hb'⟩ := between_rates (by linarith : α < (1+α)/2) hb
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (sub_pos.mpr hβ')
  exact ⟨β,γ,hα.trans hβ,hγ,hb',switch_rates hα hβ hγ (by linarith only [hγ'])⟩

theorem Sparse.less (h : Sparse k f g) (he : v^n ≤ 2^k) :
    (Noise.edits f g:ℝ)*v^n ≤ 2^n := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by exact_mod_cast h)

theorem EditTolerance.sparse (h : EditTolerance b M) (hb : 0<b) (hβ : 0<β)
    (he : b < (2:ℝ)^β) :
    ∀ᶠ n in atTop, ∀ f g, Sparse (width β n) f g → M n f g := by
  obtain ⟨v,hv,hv'⟩ := exists_between he
  filter_upwards [h v hv,Dense.growth (show PolynomiallyBounded (fun _ => 2)
    by fun_prop) (hb.trans hv) hv'] with n hn hu
  have hh := (rate_bounds hβ 0 n).2
  simp only [rate,Nat.zero_add,pow_one] at hh
  push_cast at hu
  exact fun f g hs => hn f g (hs.less (by linarith only [hu,hh] : v^n ≤ 2^width β n))

end Coherent.Quotients.Fusion

end QGCT.Masking
