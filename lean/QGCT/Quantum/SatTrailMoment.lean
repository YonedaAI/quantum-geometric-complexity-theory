module

public import QGCT.Quantum.SatTrailHarmonic

/-!
# Accounting for correlations among the same gate at every threshold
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

variable {series : ℕ → Row C}

variable {d : ℝ}

lemma step_moment {x y b a : ℝ} (hx : x ≤ b) (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : y ≤ 1) :
    (x+a*y)^2 ≤ x^2 + (2*b+a)*a*y := by
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg ha hy),
    mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg a) hy)]

lemma Row.moment_le (C : Circuit signature L 1) (series : ℕ → Row C) (k : ℕ) :
    moment C series (k+1) ≤ moment C series k +
      (2 * baseSum C series k + rate C series k) * attenuate k := by
  let b := baseSum C series k
  let a := rate C series k
  have hi (w : Pins C) :
      indexed C series (k+1) w ^ 2 ≤ indexed C series k w ^ 2 +
        (2*b+a)*a*(series k).atGate w := by
    have he : indexed C series (k+1) w =
        indexed C series k w + rate C series k * (series k).atGate w :=
      sum_range_succ _ _
    rw [he]
    exact step_moment indexed_le rate_pos.le ((series k).nonneg w) ((series k).upper w)
  have hs := sum_le_sum (s:=signals C) (fun w _ => hi w)
  rw [sum_add_distrib,← mul_sum,← Row.amount] at hs
  have hb : baseSum C series (k+1) = b+a := sum_range_succ _ _
  rw [moment,moment,hb,← rate_eq C series k]
  unfold a b at *
  linarith only [hs]

/-- At most three times the sum of the individual reciprocal
denominators, even if the same actual gates survive all thresholds. -/
theorem Row.potential (C : Circuit signature L 1) (series : ℕ → Row C) (k : ℕ) :
    moment C series k + 4 * attenuate k * baseSum C series k ≤ 3 * kernelSum C series k := by
  induction k with
  | zero => simp [baseSum,moment,kernelSum,indexed]
  | succ k ih =>
    have hb : baseSum C series (k+1) = baseSum C series k + rate C series k :=
      sum_range_succ _ _
    have hk : kernelSum C series (k+1) =
        kernelSum C series k + attenuate k * rate C series k :=
      sum_range_succ _ _
    rw [hb,hk,half]
    linarith only [ih,Row.moment_le C series k]

lemma Row.moment_kernel (C : Circuit signature L 1) (series : ℕ → Row C) (k : ℕ) :
    moment C series k ≤ 3 * kernelSum C series k :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (attenuate_pos k).le)
    base_nonneg)).trans (Row.potential C series k)


end QGCT.Quantum.SatTrail
