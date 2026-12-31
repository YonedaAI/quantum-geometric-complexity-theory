module

public import QGCT.Quantum.SatTrailScales

/-!
# A squared logarithm in aggregate gate demand
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {series : ℕ → BitString n → Finset (Pins C)}

theorem Scales.density (hf : Scales C e series) (hp : Projection e)
    (hg : response C e = parity n) (k : ℕ) :
    ((n:ℝ)*k)^2 ≤ (2*C.size+1) *
      (scale k + ∑ w ∈ signals C, demand C e series k w ^ 2) := by
  have hs : (∑ w ∈ signals C, Real.sqrt (width C id w) * demand C e series k w)^2 ≤
      (∑ w ∈ signals C, (width C id w:ℝ)) * (∑ w ∈ signals C, demand C e series k w ^ 2) := by
    have hh := sum_mul_sq_le_sq_mul_sq (signals C)
      (fun w => Real.sqrt (width C id w)) (demand C e series k)
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using hh
  have ht : (Real.sqrt (termWidth C id (C.outputs 0)) * (2:ℝ)^k)^2 ≤
      (termWidth C id (C.outputs 0):ℝ) * scale k := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),scale_cast]
  have hw : (termWidth C id (C.outputs 0):ℝ) + (∑ w ∈ signals C, (width C id w:ℝ)) ≤
      2*C.size+1 := by
    rw [add_comm]
    exact_mod_cast width_bound C id
  exact ((pow_le_pow_left₀ (by positivity) (hf.combine hp hg k) 2).trans
    (sq_add (by positivity) (by positivity) (by positivity) (by positivity) ht hs)).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))

lemma demand_moment {x y a : ℝ} (ha : 0 ≤ a) (hx : x ≤ a) (hy : 0 ≤ y) (hu : y ≤ 1) :
    (x+a*y)^2 ≤ x^2 + 3*a^2*y := by
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg ha hy),
    mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg a) hy)]

lemma demand_square (C : Circuit signature L 1) (e : BitString n → BitString L)
    (series : ℕ → BitString n → Finset (Pins C))
    (k : ℕ) (w : Pins C) :
    demand C e series k w ^ 2 ≤ 3 * ∑ i ∈ range k, scale i * exposure C e (series i) w := by
  induction k with
  | zero => simp [demand]
  | succ k ih =>
    have hh : demand C e series (k+1) w = demand C e series k w + 2^k * exposure C e (series k) w :=
      sum_range_succ _ _
    rw [hh,sum_range_succ,scale_cast,mul_add]
    refine (demand_moment (by positivity) demand_le exposure_nonneg exposure_le).trans ?_
    rw [← mul_assoc]
    exact add_le_add_left ih _


end QGCT.Quantum.SatTrail
