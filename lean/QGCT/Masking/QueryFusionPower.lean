module

public import QGCT.Masking.QueryFusionPrecision

/-!
# Transferring an arbitrary usable power on a quotient tree

The factor two loss from binary acceptance or transcript variation is
permitted at inverse-table-size precision. The four-step lattice for
even moments supplies the strict two-point certificate.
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

def error (b : ℝ) (n : ℕ) := 2*(1/b^n)

theorem allowed (hb : 2 ≤ b) : ∀ᶠ n in atTop, Allows n (error b n) := by
  have hp : 0 < b := by linarith
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine Or.inr ⟨hn,?_⟩
  have hu : (2:ℝ)^n/b^n ≤ 1 := (div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) hb _)
  rw [error,mul_assoc,one_div,inv_mul_eq_div]
  linarith only [hu]

theorem precision (ha : 0 < α) (hb : 0 < b) (he : rate α c ≤ b^2) :
    Precision (width α) c (error b) := by
  refine ⟨257,by decide,?_⟩
  filter_upwards [(wide ha).growth (show PolynomiallyBounded (fun _ => 257) by fun_prop)
    (by norm_num : (1:ℝ)<2)] with n hn
  refine ⟨by exact_mod_cast hn,by unfold error;positivity,?_⟩
  have hh := (rate_bounds ha c n).1.trans
    (pow_le_pow_left₀ (by unfold rate; positivity) he n)
  rw [Dense.swapped b 2 n] at hh
  rw [error,mul_pow,mul_assoc ((2:ℝ)^2),one_div,inv_pow,inv_mul_eq_div]
  have ht := (div_le_one (by positivity)).mpr hh
  norm_num
  linarith only [ht]

theorem at_power (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (he : rate α (c+1) ≤ b^2) (hs : Mixed.Sees W b M) :
    Upper α (Joint.orders W (c+1)) M := by
  apply localize hl
  intro r K hK f g h
  let O n := ({2*K n} : Set ℕ)
  have ho : Enough O := Magnitude.enough_iff.mpr ⟨K,hK,Eventually.of_forall fun _ => rfl⟩
  have hh : ∀ᶠ n in atTop, Tree (width α n) r (g n) ∧
      Reads id O (c+1) (error b) n (f n) (g n) := by
    filter_upwards [h,hs] with n hn hm
    refine ⟨hn.1,?_⟩
    intro d hd
    have hd' : d = 2*K n := hd
    subst d
    rcases hn.2 with h'|⟨hw,ht⟩
    · intro xs
      rw [h',sub_self,abs_zero,error]
      have : 0 < b := by linarith
      positivity
    rw [near_iff]
    have hu : error b n * (2^n)^(c+1) = 2*(2^(c+1)/b)^n := by
      rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
    change Cycles.Close (f n) (g n) (c+1) _ (error b n * (2^n)^(c+1))
    rw [hu]
    exact hm _ _ ht _ _ hw
  have hu := core (linear_width hl) (precision ha (by linarith : 0 < b) he)
  have hm := (linear_width hl).poly
  exact ⟨hu.1.ambient gate (by fun_prop) hm (within hl) ho (allowed hb) r f g hh,
    hu.2.ambient price (by fun_prop) hm (within hl) ho (allowed hb) r f g hh⟩

theorem seen (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b) (hs : Mixed.Sees W b M) :
    Upper α (Mixed.admitted W (adjust α b)) M := by
  apply power
  intro c hc he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  exact at_power ha hl hb ((admitted_iff ha (by linarith : 0 ≤ b)).mp he) hs

end Coherent.Quotients.Fusion

end QGCT.Masking
