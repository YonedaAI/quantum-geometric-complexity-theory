module

public import QGCT.Quantum.SatBandLedger

/-!
# A cubic balancing scale for a given clipping level
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBand

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional SatTrail SatContrast

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {d Z N : ℝ}

def threshold (Z : ℝ) : ℕ := ⌊Z^2⌋₊

def Calibrated (C : Circuit signature L 1) (d N Z : ℝ) :=
  1 ≤ Z ∧ (2*C.size+1:ℝ)*Z^3 = d*N

theorem calibrate (C : Circuit signature L 1) (h : (2*C.size+1:ℝ) ≤ d*N) :
    ∃ Z, Calibrated C d N Z := by
  let x := d*N / (2*C.size+1:ℝ)
  have hx : 1 ≤ x := (one_le_div (by positivity)).mpr h
  refine ⟨x ^ ((3:ℕ)⁻¹:ℝ),Real.one_le_rpow hx (by positivity),?_⟩
  rw [Real.rpow_inv_natCast_pow (zero_le_one.trans hx) (by norm_num : (3:ℕ) ≠ 0)]
  exact mul_div_cancel₀ _ (by positivity)

lemma threshold_pos (h : 1 ≤ Z) : 1 ≤ threshold Z :=
  Nat.le_floor (by simpa using (one_le_pow₀ h (n:=2)))

lemma threshold_le (Z : ℝ) : (threshold Z:ℝ) ≤ Z^2 := Nat.floor_le (sq_nonneg _)

lemma above {c : ℕ} (hc : threshold Z < c) : Z ≤ Real.sqrt c := by
  have h := Nat.lt_floor_add_one (Z^2)
  exact Real.le_sqrt_of_sq_le (h.le.trans (by exact_mod_cast (show threshold Z + 1 ≤ c from hc)))


end QGCT.Quantum.SatBand
