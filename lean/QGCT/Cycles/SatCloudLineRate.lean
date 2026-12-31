module

public import QGCT.Cycles.SatCloudLine

/-!
# Uniform finite thresholds for the leading quadratic line price

A fixed relative discount from the SAT price forces an explicit cloud.
The bounds hold uniformly over fields, nonconstant scalar encodings
and all calibrated rates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

theorem area_bounds (n : ℕ) :
    4*(area n : ℝ) ≤ (n:ℝ)^2 ∧ (n:ℝ)^2 ≤ 4*(area n : ℝ)+3 := by
  exact_mod_cast (show 4*area n ≤ n^2 ∧ n^2 ≤ 4*area n+3 by unfold area;omega)

theorem lower_estimate {P : ℝ} {D : ℕ}
    (hb : (area n : ℝ) ≤ 8*P + (n+1:ℝ)*D)
    (hn : (q+1)*(8*D+3) ≤ n) :
    (q:ℝ)*n^2 ≤ 32*(q+1:ℝ)*P := by
  have hn' : (q+1:ℝ)*(8*D+3) ≤ n := by exact_mod_cast hn
  have hp : (1:ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by nlinarith)
  have he : (n:ℝ)^2 ≤ 32*P + n*(8*D+3:ℝ) := by
    nlinarith only [(area_bounds n).2,hb,hp,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg D)]
  nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (q:ℝ)+1),
    mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n)]

theorem upper_estimate {P : ℝ} {D : ℕ}
    (hb : 8*(8*(q:ℝ))*P ≤ (8*(q:ℝ)+4)*area n + (n+1:ℝ)*D)
    (hn : 2*D ≤ n) (hp : 1 ≤ n) :
    32*(q:ℝ)*P ≤ (q+1:ℝ)*n^2 := by
  have hn' : 2*(D:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hp
  nlinarith only [hb,mul_le_mul_of_nonneg_left (area_bounds n).1
    (by positivity : 0 ≤ 8*(q:ℝ)+4),mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg D),
    mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n)]

theorem rate_lower (hη : η.Calibrated) (hφ : Function.Injective φ)
    (h : Cap f n M) (hs : M < 2^r) (hn : (q+1)*(8*low r+3) ≤ n) :
    (q:ℝ)*n^2 ≤ 32*(q+1:ℝ)*price η (φ ∘ f) n :=
  lower_estimate (price_lower hη hφ h hs) hn

theorem rate_cloud (hη : η.Calibrated) (hφ : Function.Injective φ)
    (hn : (q+1)*(8*low r+3) ≤ n)
    (hp : 32*(q+1:ℝ)*price η (φ ∘ f) n < (q:ℝ)*n^2) :
    ∃ t ≥ 2^r, Nonempty (Cloud f n t) :=
  price_cloud hη hφ (lt_of_not_ge fun hb => hp.not_ge (lower_estimate hb hn))

theorem rate_sharp (hη : η.Calibrated) (hφ : Function.Injective φ) (hq : 1 ≤ q)
    (hn : (q+1)*(8*low 0+3) ≤ n) (hn' : 2*fees (8*q) ≤ n) :
    (q:ℝ)*n^2 ≤ 32*(q+1:ℝ)*price η (φ ∘ answer) n ∧
    32*(q:ℝ)*price η (φ ∘ answer) n ≤ (q+1:ℝ)*n^2 := by
  refine ⟨rate_lower hη hφ (cap_answer n) (by decide) hn,upper_estimate ?_ hn' ?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      price_upper hη φ (by omega : 1 ≤ 8*q) n
  exact (show 0 < (q+1)*(8*low 0+3) by positivity).trans_le hn


end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
