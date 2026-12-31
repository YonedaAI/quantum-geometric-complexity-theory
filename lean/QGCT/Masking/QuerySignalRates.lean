module

public import QGCT.Masking.QuerySignalHidden

/-!
# Two quantitative ranges for the cost of lowering the certifying order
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

theorem hidden_general (hm : 0<m) (hl : m≤n) (hfit : 2^r*(k+j+1)+1 ≤ n) :
    Hidden n m r k j := by
  cases n with
  | zero => omega
  | succ n => exact (cluster le_rfl (by omega : 2^r*(k+j+1)≤n)).hidden hm hl

theorem hidden_switch (hm : 2≤m) (hk : m≤k) (hfit : 2*(k+j)+6 ≤ n+m) :
    Hidden n m 1 k j := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ k)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : p+2 ≤ n)
  have ht : 2^1*(s+j+1) ≤ u := by norm_num;omega
  have hh := (cluster (k := s) (j := j) le_rfl ht).switched p
  rwa [show n=u+1+(p+1) by omega,show 2+p=p+2 by omega,show k=s+p by omega]

theorem linear_margin (hd : 0<δ) (v : ℝ) : ∀ᶠ n : ℕ in atTop, v ≤ δ*n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (v/δ)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [mul_comm]
  exact ((div_lt_iff₀ hd).mp hm).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd.le)

theorem width_lower (hα : 0<α) (d : ℕ) : ∀ᶠ n in atTop, d ≤ width α n :=
  (linear_margin hα d).mono fun _ hn => Nat.le_floor hn

theorem width_upper (hα : 0<α) (n : ℕ) : (width α n:ℝ) ≤ α*n :=
  Nat.floor_le (by positivity)

theorem general_rates (hα : 0<α) (hl : α ≤ 1) (hβ : 0<β) (hγ : 0<γ)
    (hfit : β+γ < 1/(2:ℝ)^r) :
    ∀ᶠ n in atTop, Hidden n (width α n) r (width β n) (width γ n) := by
  have hd : 0 < 1 - (β+γ)*(2:ℝ)^r := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hfit)
  filter_upwards [width_lower hα 1,linear_margin hd ((2:ℝ)^r+1)] with n hn hu
  apply hidden_general hn (within hl n)
  have hh := mul_le_mul_of_nonneg_left (add_le_add (width_upper hβ n) (width_upper hγ n))
    (by positivity : 0 ≤ (2:ℝ)^r)
  have he : (2:ℝ)^r*(width β n + (width γ n:ℝ) + 1)+1 ≤ n := by linarith only [hu,hh]
  exact_mod_cast he

theorem switch_rates (hα : 0<α) (hβ : α<β) (hγ : 0<γ)
    (hfit : β+γ < (1+α)/2) :
    ∀ᶠ n in atTop, Hidden n (width α n) 1 (width β n) (width γ n) := by
  have hd : 0 < 1+α-2*(β+γ) := by linarith only [hfit]
  filter_upwards [width_lower hα 2,linear_margin hd 7] with n hn hu
  apply hidden_switch hn (Nat.floor_mono (mul_le_mul_of_nonneg_right hβ.le (by positivity)))
  have hh : α*n < (width α n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : (2:ℝ)*(width β n + (width γ n:ℝ))+6 ≤ n+(width α n:ℝ) := by
    linarith only [hu,hh,width_upper (hα.trans hβ) n,width_upper hγ n]
  exact_mod_cast he

end Coherent.Quotients.Fusion

end QGCT.Masking
