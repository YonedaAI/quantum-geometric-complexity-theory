module

public import QGCT.Quantum.SatTrailMoment

/-!
# A simultaneous reciprocal bound for conditional uncertainty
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

lemma Profile.weighted (hf : Profile C d series) (k : ℕ) :
    d * kernelSum C series k ≤ Real.sqrt (termWidth C id (C.outputs 0)) * baseSum C series k +
      ∑ w ∈ signals C, Real.sqrt (width C id w) * indexed C series k w := by
  have hi (i : ℕ) :
      d * (attenuate i * rate C series i) ≤
        Real.sqrt (termWidth C id (C.outputs 0)) * rate C series i +
          ∑ w ∈ signals C, Real.sqrt (width C id w) * (rate C series i * (series i).atGate w) := by
    have h := hf i
    unfold Test at h
    rw [scale_root] at h
    have hu := mul_le_mul_of_nonneg_right h
      (mul_nonneg (attenuate_pos i).le (rate_pos (C:=C) (series:=series) (k:=i)).le)
    refine hu.trans_eq ?_
    have ha : (2:ℝ)^i * attenuate i = 1 := by rw [attenuate];field_simp
    rw [← mul_assoc, mul_assoc _ ((2:ℝ)^i),ha,mul_one,add_mul,sum_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun w _ => by ring)
  have hh := sum_le_sum (s:=range k) (fun i _ => hi i)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hh
  refine hh.trans_eq ?_
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun w _ => (mul_sum _ _ _).symm

lemma Profile.square (hf : Profile C d series) (hd : 0 ≤ d) (k : ℕ) :
    (d * kernelSum C series k)^2 ≤ (2*C.size+1) * moment C series k := by
  have hs : (∑ w ∈ signals C, Real.sqrt (width C id w) * indexed C series k w)^2 ≤
      (∑ w ∈ signals C, (width C id w:ℝ)) * (∑ w ∈ signals C, indexed C series k w ^ 2) := by
    have hh := sum_mul_sq_le_sq_mul_sq (signals C)
      (fun w => Real.sqrt (width C id w)) (indexed C series k)
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using hh
  have ht : (Real.sqrt (termWidth C id (C.outputs 0)) * baseSum C series k)^2 ≤
      (termWidth C id (C.outputs 0):ℝ) * baseSum C series k ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hw : (termWidth C id (C.outputs 0):ℝ) + (∑ w ∈ signals C, (width C id w:ℝ)) ≤
      2*C.size+1 := by
    rw [add_comm]
    exact_mod_cast width_bound C id
  exact ((pow_le_pow_left₀ (mul_nonneg hd kernel_nonneg)
    (hf.weighted k) 2).trans
    (sq_add (by positivity) (by positivity) (by positivity) (by positivity) ht hs)).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))

/-- The same output and the same reused gates are charged once for
all dyadic thresholds, with no disjointness or independence condition. -/
theorem Profile.harmonic (hf : Profile C d series) (hd : 0 ≤ d) (k : ℕ) :
    d^2 * (∑ i ∈ range k, 1 / ((scale i:ℝ) * (1 + (series i).amount))) ≤
      3 * (2*C.size+1) := by
  rw [← kernel_eq]
  rcases (kernel_nonneg (C:=C) (series:=series) (k:=k)).eq_or_lt with h|h
  · rw [← h,mul_zero]
    positivity
  have hh := (hf.square hd k).trans
    (mul_le_mul_of_nonneg_left (Row.moment_kernel C series k) (by positivity))
  exact le_of_mul_le_mul_right (by linarith only [hh]) h


theorem Scales.harmonic {F : ℕ → BitString n → Finset (Pins C)} (hf : Scales C e F)
    (hp : Projection e) (hg : response C e = parity n) (k : ℕ) :
    (n:ℝ)^2 * (∑ i ∈ range k, 1 / ((scale i:ℝ) * (1 + uncertaintySum C e (F i)))) ≤
      3 * (2*C.size+1) := by
  have hh := (hf.profile hp hg).harmonic (Nat.cast_nonneg _) k
  simpa only [(hf _).amount] using hh

end QGCT.Quantum.SatTrail
