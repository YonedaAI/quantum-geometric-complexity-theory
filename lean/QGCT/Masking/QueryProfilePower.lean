module

public import QGCT.Masking.QueryProfileRule

/-!
# Pointwise comparison from one usable power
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

theorem at_moment (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (he : rate α (c+1) ≤ b^2) (hs : Mixed.Sees W b M) :
    Transfer α (Joint.orders W (c+1)) M := by
  obtain ⟨p,hp,ht⟩ := precision ha (by linarith : 0 < b) he
  apply derive (fun n => momentTest (c+1) (error b n)) (c := c) hl
    (fun _ => moment_rule ..) hp
  · intro r
    filter_upwards [hs,allowed hb] with n hn hh
    intro t hrt hw f g hg h
    have hu : Near f g (c+1) (2*t) (error b n) := by
      rw [near_iff]
      have hu : error b n * (2^n)^(c+1) = 2*(2^(c+1)/b)^n := by
        rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
      rw [hu]
      exact hn _ _ h _ _ hw
    exact ⟨t,le_rfl,hu,hu.shared ((Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_succ r)).trans hrt) hh hg⟩
  filter_upwards [ht] with n hn
  intro u hu k hk f g t h ht
  exact (Near.protected h ht hn.1 hn.2.1 hn.2.2).bounds (by omega) hk

theorem at_support (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (hb : 2 ≤ b) (he : rate α (c+1) ≤ a*b^2) :
    Transfer α (Joint.orders (Mixed.doubled W) (c+1)) (Joint.sparse W Q b) := by
  obtain ⟨C,hC⟩ := frame_estimate ha hl hq hb he
  obtain ⟨p,hp⟩ := exists_nat_gt (16*16384^2*|C| + 1)
  have hp' : 16*16384^2*C < (p:ℝ) := by linarith only [hp,le_abs_self C]
  have hu : 0 < p := by
    exact_mod_cast (show (0:ℝ) < p by linarith only [hp,abs_nonneg C])
  apply derive (fun n => supportedTest (c+1) (Q n) (1/b^n)) (c := c) hl
    (fun _ => supported_rule ..) (show 0 < 2*p by positivity)
  · intro r
    filter_upwards [allowed hb] with n hn
    rintro t ht ⟨l,hl',hw⟩ f g hg h
    have hv := h l _ hw
    have hu := observed hv
    have hr : 2^r ≤ l/2 := by
      rw [pow_succ] at ht
      omega
    exact ⟨l,by omega,⟨hu,observed hv.symm⟩,
      (hu.close (2*(l/2)) (Nat.mul_div_le ..)).shared hr hn hg⟩
  filter_upwards [hC,(wide ha).growth (show PolynomiallyBounded (fun _ => p) by fun_prop)
    (by norm_num : (1:ℝ)<2)] with n hn hh
  intro u hu k hk f g t h ht
  exact (h.1.uniform hn.1 (by exact_mod_cast hh) ht hn.2 hp').bounds (by omega) hk

end Coherent.Quotients.Fusion

end QGCT.Masking
