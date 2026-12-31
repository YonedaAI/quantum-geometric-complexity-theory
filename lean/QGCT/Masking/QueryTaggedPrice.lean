module

public import QGCT.Masking.QueryTaggedPrecision
public import QGCT.Masking.QueryEntropyScale

/-!
# Matching support costs up to a polynomial factor

At the achieved signal level the initial support times the square of
the column supports has to pay the edit size times M^(c−1), up to a
polynomial and the explicit query factor. For c+1 queries all
intervening columns of the matching measurement have support one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (distance)
open Coherent.Dense.Quadratic (Sparse bits amount_sq)

variable {n c d r q m k t j : ℕ} {L : ℝ} {f g : BooleanFunction (n+2)} {p : ℕ → ℕ}

def target (n c m : ℕ) := m * (2^n)^(c-1)

def overhead (c : ℕ) := 16 * (4*c*(8*c)^2)

def support (n c m : ℕ) := Nat.clog 2 (samples n c m) + 3

def lossFactor (n d k c : ℕ) := (2^(c+1) * constant n d k c)^2

theorem support_upper (hc : 0 < c) (hm : 0 < m) :
    2^support n c m ≤ overhead c * target n c m := by
  have hh : 0 < samples n c m := by unfold samples;positivity
  rw [support,pow_add]
  apply (Nat.mul_le_mul_right _ (Entropy.dyadic_upper hh)).trans
  unfold samples overhead target
  exact le_of_eq (by ring)

theorem cost_lower (hc : 0 < c) (hm : 0 < m) (he : gap n c m ≤ L * error n m d k c) :
    (target n c m:ℝ) ≤ lossFactor n d k c * L^2 := by
  have ht : root n ^ (c+1) = root n ^ (c-1) * 2^n := by
    rw [← root_sq,← pow_add,show c-1+2 = c+1 by omega]
  have hp := root_pos n
  have hr : (m:ℝ) * root n ^ (c-1) ≤ 2^(c+1)*constant n d k c*L*Real.sqrt m := by
    rw [gap,error,ht] at he
    field_simp at he
    linarith only [he]
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,Dense.swapped (root n),root_sq,mul_pow _ (Real.sqrt m),
    Real.sq_sqrt (by positivity),mul_pow _ L] at hs
  unfold target lossFactor
  push_cast
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  linarith only [hs]

def Requires (f g : BooleanFunction (n+2)) (c d k m : ℕ) :=
  ∀ j ≥ c, ∀ r, 2*r ≤ d → ∀ F : Experiment (n+2) r,
    gap n c m ≤ distance F j g f →
    ∀ q p, Sparse F q p → target n c m ≤ lossFactor n d k c * 2^bits r q p

theorem Controls.lower (hc : 0 < c) (hm : 0 < m)
    (h : Controls f g c d (error n m d k c)) : Requires f g c d k m := by
  intro j hj r hr F hF q p hp
  have he : 0 ≤ error n m d k c := by have := root_pos n;unfold error;positivity
  have hh := cost_lower hc hm (hF.trans (h.detect he hj hr hp.bound))
  rw [amount_sq] at hh
  exact_mod_cast hh

theorem monomial {F : Experiment (n+2) r} (h : Requires f g c d k m)
    (hj : c ≤ j) (hr : 2*r ≤ d) (hF : gap n c m ≤ distance F j g f)
    (hp : Sparse F q (fun _ => 0)) :
    target n c m ≤ lossFactor n d k c * 2^(4*r) * 2^q := by
  simpa only [bits,sum_const_zero,mul_zero,Nat.add_zero,pow_add,mul_comm (2^q),mul_assoc]
    using h _ hj _ hr F hF _ _ hp

end Coherent.Tagged

end QGCT.Masking
