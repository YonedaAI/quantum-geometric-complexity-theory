module

public import QGCT.Quantum.SatBandScale

/-!
# Clipping the true conditional formula cost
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

/-- A reply whose cost is too high compared with its uncertainty
does not contribute. Neither do the replies below the threshold. -/
def bill (Z N : ℝ) (c : ℕ) (u : ℝ) :=
  if Z * Real.sqrt c < 4*N*u then min (N*u^2) (c*u) else 0

lemma bill_le {u : ℝ} (Z : ℝ) (hN : 0 ≤ N) (c : ℕ) (hu : 0 ≤ u) :
    bill Z N c u ≤ min (N*u^2) (c*u) := by
  unfold bill
  split
  · exact le_rfl
  exact le_min (by positivity) (by positivity)

lemma local_le {c : ℕ} {u : ℝ} (hZ : 0 < Z) (hN : 0 ≤ N) (hu : 0 ≤ u)
    (hc : threshold Z < c) :
    Z^2 * localPrice (2*N/Z) c u ≤ 4*N * bill Z N c u := by
  unfold bill
  split
  · have hx := localPrice_le (by positivity : 0 ≤ 2*N/Z) hu c
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (hx.trans (min_le_left _ _)) (sq_nonneg Z)).trans_eq ?_
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) (sq_nonneg Z)).trans ?_
    have hh := mul_le_mul_of_nonneg_right (above hc) (Real.sqrt_nonneg c)
    rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hN hu)]
  rename_i h
  have hh := mul_le_mul_of_nonneg_right (not_lt.mp h) (Real.sqrt_nonneg c)
  have hx : 2*(2*N/Z) * Real.sqrt c * u ≤ c := by
    field_simp
    linarith only [hh,congrArg (Z * ·) (Real.sq_sqrt (Nat.cast_nonneg c))]
  rw [localPrice,max_eq_left (sub_nonpos.mpr hx),mul_zero,mul_zero]

def weight (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (Z N : ℝ) (w : Pins C) (x : BitString n) :=
  bill Z N (localSize C e univ (F x) x w) (score C e F w x)

def moving (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (Z N : ℝ) :=
  mean C F (weight C e F Z N)

lemma ledger_bound (hf : Schedule C e R (threshold Z) univ F) (hZ : 0 < Z) (hN : 0 ≤ N) :
    Z^2 * (ledger C e (ones n) univ F (2*N/Z) / energy (ones n) univ) ≤
      4*N * moving C e F Z N := by
  change Z^2 * mean C F (fun w x => localPrice (2*N/Z) (localSize C e univ (F x) x w)
    (score C e F w x)) ≤ _
  rw [moving,mean_mul,mean_mul]
  exact mean_mono fun x w hw => local_le hZ hN score_nonneg ((hf x (mem_univ _) w).mp hw).2


end QGCT.Quantum.SatBand
