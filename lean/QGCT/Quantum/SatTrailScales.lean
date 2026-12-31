module

public import QGCT.Quantum.SatTrailRows

/-!
# Dyadic thresholds for the same fixed circuit and projection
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

def scale (i : ℕ) := (2^i)^2

lemma scale_pos (i : ℕ) : 1 ≤ scale i := by unfold scale; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

lemma scale_cast (i : ℕ) : (scale i:ℝ) = ((2:ℝ)^i)^2 := by simp [scale]

lemma scale_root (i : ℕ) : Real.sqrt (scale i) = (2:ℝ)^i := by
  rw [scale_cast,Real.sqrt_sq (by positivity)]

lemma geometric (k : ℕ) : (∑ i ∈ range k, (2:ℝ)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ];linarith

/-- Use the same candidates at every threshold, and recompute the
conditional minimum at each request. -/
def Scales (C : Circuit signature L 1) (e : BitString n → BitString L)
    (series : ℕ → BitString n → Finset (Pins C)) :=
  ∀ i, Schedule C e (signals C) (scale i) univ (series i)

theorem scales_exist (C : Circuit signature L 1) (e : BitString n → BitString L) :
    ∃ series, Scales C e series := by
  choose F hF using (fun i => schedule_exists C e (signals C) (scale i) univ)
  exact ⟨F,hF⟩

def demand (C : Circuit signature L 1) (e : BitString n → BitString L)
    (series : ℕ → BitString n → Finset (Pins C))
    (k : ℕ) (w : Pins C) := ∑ i ∈ range k, 2^i * exposure C e (series i) w

lemma demand_nonneg : 0 ≤ demand C e series k w :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) exposure_nonneg

lemma demand_le : demand C e series k w ≤ (2:ℝ)^k := by
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le_one) (geometric k).le)
  exact sum_le_sum fun _ _ => mul_le_of_le_one_right (by positivity) exposure_le

theorem Scales.combine (hf : Scales C e series) (hp : Projection e)
    (hg : response C e = parity n) (k : ℕ) :
    (n:ℝ)*k ≤ Real.sqrt (termWidth C id (C.outputs 0)) * 2^k +
      ∑ w ∈ signals C, Real.sqrt (width C id w) * demand C e series k w := by
  have hd : (n:ℝ) ≤ drift (response C e) := by rw [hg];exact parity_sensitivity _
  have hi (i) (_ : i ∈ range k) := hd.trans ((hf i).projected hp (scale_pos i))
  have hh := sum_le_sum hi
  simp only [sum_const,card_range,nsmul_eq_mul,scale_root,add_mul,sum_add_distrib,
    sum_mul,← mul_sum] at hh
  have hu : ∑ i ∈ range k, (2:ℝ)^i ≤ 2^k :=
    (le_add_of_nonneg_right zero_le_one).trans (geometric k).le
  rw [mul_comm (n:ℝ)]
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)) ?_)
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun w _ => by
    rw [demand,mul_sum]
    exact sum_congr rfl fun i _ => by ring)


end QGCT.Quantum.SatTrail
