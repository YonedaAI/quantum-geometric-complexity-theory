module

public import QGCT.Quantum.UniversalChoose

/-!
# A summable bound for failures of small-set expansion
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

private lemma rate {x y : ℝ} (hx : 0 < x) (hy : 1000*x ≤ y) :
    (3*(2*y)/x) * (3*y/(5*x))^5 * (5*x/y)^8 ≤ 1/4 := by
  have hp : 0 < y := by linarith only [hx,hy]
  have he : (3*(2*y)/x) * (3*y/(5*x))^5 * (5*x/y)^8 =
      182250*x^2/y^2 := by field_simp;ring
  rw [he,div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) hy 2
  linarith only [hh,sq_nonneg x]

lemma sparse_estimate (hs : 0 < s) (hn : n = 2*m) (hd : 2000*s ≤ n) :
    (n.choose s : ℝ) * (m.choose (5*s) : ℝ) * (5*s/m : ℝ)^(8*s) ≤ ((1:ℝ)/4)^s := by
  have h₁ := choose_bound (n:=n) (by omega) hs (by omega)
  have h₂ := choose_bound (n:=m) (k:=5*s) (by omega) (by omega) (by omega)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)).trans
  have h₃ : 1000*(s:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1000*s ≤ m by omega)
  rw [hn,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,
    pow_mul _ 5,pow_mul _ 8,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (rate (by positivity) h₃) _


end QGCT.Quantum.Universal
