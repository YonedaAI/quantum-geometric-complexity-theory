module

public import QGCT.Quantum.SatBandCost

/-!
# Counting an entire clipped charge at most once per shared gate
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

def volume (C : Circuit signature L 1) (e : BitString n → BitString L)
    (N : ℝ) (P : Finset (Pins C)) :=
  ∑ w ∈ signals C \ P, min N (least C e w univ:ℝ)

def totalCost (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) :=
  ∑ w ∈ signals C \ P, least C e w univ

lemma volume_le : volume C e N P ≤ totalCost C e P := by
  rw [totalCost,Nat.cast_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

lemma weight_le (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (hp : Projection e) (hN : 0 ≤ N) (Z : ℝ) (w : Pins C) (x : BitString n) :
    weight C e F Z N w x ≤ min N (least C e w univ:ℝ) * score C e F w x := by
  have hc : localSize C e univ (F x) x w ≤ least C e w univ := least_mono hp _ (subset_univ _)
  rw [min_mul_of_nonneg _ _ score_nonneg]
  exact (bill_le Z hN _ score_nonneg).trans (min_le_min
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one score_nonneg score_le (by norm_num)) hN)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) score_nonneg))

theorem distinct (hf : Schedule C e (signals C) t univ F) (hp : Projection e)
    (hN : 0 ≤ N) (Z : ℝ) :
    moving C e F Z N ≤ ∑ w ∈ signals C, min N (least C e w univ:ℝ) * exposure C e F w := by
  rw [← hf.tally_sum]
  exact mean_mono fun x w _ => weight_le C F hp hN Z w x

lemma erase (hf : Schedule C e (signals C) t univ F) (hp : Projection e)
    (hN : 0 ≤ N) (Z : ℝ) (P : Finset (Pins C)) :
    moving C e F Z N ≤ P.card * N + volume C e N P := by
  have hh := (distinct hf hp hN Z).trans (sum_le_sum (s:=signals C) fun w _ =>
    mul_le_of_le_one_right (le_min hN (Nat.cast_nonneg _)) exposure_le)
  refine hh.trans ?_
  have hs : signals C ⊆ P ∪ (signals C \ P) := by
    intro w hw
    by_cases h : w ∈ P
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hw,h⟩)
  have hd : Disjoint P (signals C \ P) :=
    disjoint_left.mpr fun _ hw he => (mem_sdiff.mp he).2 hw
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => le_min hN (Nat.cast_nonneg _))).trans ?_
  rw [sum_union hd]
  have hu := sum_le_sum (s:=P) fun w _ => (min_le_left N (least C e w univ:ℝ))
  rw [sum_const,nsmul_eq_mul] at hu
  exact add_le_add_left hu _


end QGCT.Quantum.SatBand
