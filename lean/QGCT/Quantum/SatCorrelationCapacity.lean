module

public import QGCT.Quantum.SatCorrelationResidual

/-!
# Residual pair graphs and a spectral lower bound
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
/-- An arbitrary weighted graph of pairs. The per-bit capacity is one
at each input. Pairs may differ in many positions. -/
structure Capacity (W : BitString n → BitString n → ℝ) : Prop where
  positive : ∀ x y, 0 ≤ W x y
  symmetric : ∀ x y, W x y = W y x
  limit : ∀ x i, addressIncidence (W x) x id i ≤ 1

structure Residual (W : BitString n → BitString n → ℝ) (θ : BitString n → I)
    (h : BooleanFunction n) : Prop extends Capacity W where
  same : ∀ x y, W x y ≠ 0 → θ x = θ y
  opposite : ∀ x y, W x y ≠ 0 → h x ≠ h y

def scaleBy (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ)
    (x y : BitString n) := W x y * (p x * p y)

def quotient (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ) :=
  mass (scaleBy W p) / energy p univ

lemma compare_abs (hw : Capacity W) (p : BitString n → ℝ) :
    |mass (scaleBy W p)| ≤ mass (scaleBy W (fun x => |p x|)) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_)
  simp only [scaleBy,abs_mul,abs_of_nonneg (hw.positive x y)]

variable [Fintype I]

theorem Residual.signal (hw : Residual W θ h)
    (hf : Signals θ h (fun _ => M)) (p : BitString n → ℝ) :
    |mass (scaleBy W p)| ≤ Real.sqrt M * energy p univ := by
  let q := fun x => |p x|
  have hb := weighted_signal hw.positive hw.symmetric hw.limit hw.same q hf
  refine (compare_abs hw.toCapacity p).trans ?_
  have he : mass (scaleBy W q) = crossing (scaleBy W q) h univ := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : W x y = 0
    · simp [scaleBy,hxy]
    simp [hw.opposite _ _ hxy]
  change mass (scaleBy W q) ≤ _
  rw [he]
  exact hb.trans_eq (by simp only [q,sq_abs,energy,mul_sum])

theorem Residual.leaf (hw : Residual W θ h)
    (hf : Signals θ h (fun _ => M)) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ M := by
  have hh := hw.signal hf p
  rcases (energy_nonneg p univ).eq_or_lt with he|he
  · simp [quotient,← he]
  rw [quotient,div_pow,div_le_iff₀ (by positivity : 0 < energy p univ ^ 2)]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at ht

end QGCT.Quantum.SatCorrelation
