module

public import QGCT.Quantum.SatTrailDensity

/-!
# Demand paid by truncated minimum formula sizes after deletion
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

lemma Scales.uncertainty_eq (hf : Scales C e series) (i : ℕ) :
    uncertaintySum C e (series i) = ∑ w ∈ signals C, exposure C e (series i) w :=
  (hf i).uncertainty_eq

/-- Counts selected gates only on those paths where they retain
high formula complexity despite every earlier answer. -/
theorem Scales.average_load (hf : Scales C e series) (hp : Projection e)
    (hg : response C e = parity n) (k : ℕ) :
    ((n:ℝ)*k)^2 ≤ (2*C.size+1) *
      (scale k + 3 * ∑ i ∈ range k, scale i * uncertaintySum C e (series i)) := by
  refine (hf.density hp hg k).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
  refine (sum_le_sum fun w _ => demand_square C e series k w).trans_eq ?_
  rw [← mul_sum,sum_comm]
  simp only [hf.uncertainty_eq,mul_sum]

lemma Scales.global (hf : Scales C e series) (hp : Projection e) (k : ℕ) (w : Pins C) :
    demand C e series k w ^ 2 ≤ 4 * (least C e w univ:ℝ) := by
  induction k with
  | zero => simp [demand]
  | succ k ih =>
    by_cases hm : least C e w univ ≤ scale k
    · simpa only [demand,sum_range_succ,(hf k).ignores hp hm,mul_zero,add_zero] using ih
    have hu := pow_le_pow_left₀ (demand_nonneg (C:=C) (e:=e) (series:=series) (k:=k+1) (w:=w))
      demand_le 2
    have hh : (scale k:ℝ) ≤ least C e w univ := Nat.cast_le.mpr (not_le.mp hm).le
    rw [scale_cast] at hh
    rw [pow_succ (2:ℝ) k] at hu
    linarith only [hu,hh]

def clipped (C : Circuit signature L 1) (e : BitString n → BitString L)
    (k : ℕ) (w : Pins C) := min (scale k) (least C e w univ)

lemma Scales.clipped_bound (hf : Scales C e series) (hp : Projection e) (k : ℕ) (w : Pins C) :
    demand C e series k w ^ 2 ≤ 4 * (clipped C e k w:ℝ) := by
  unfold clipped
  rw [Nat.cast_min,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  refine le_min ?_ (hf.global hp k w)
  rw [scale_cast]
  exact (pow_le_pow_left₀ demand_nonneg demand_le 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))


end QGCT.Quantum.SatTrail
