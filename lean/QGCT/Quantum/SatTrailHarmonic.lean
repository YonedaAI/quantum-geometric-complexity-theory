module

public import QGCT.Quantum.SatTrailCommon

/-!
# Weights adjusted for the mean number of new requests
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

def attenuate (i : ℕ) : ℝ := 1 / (2:ℝ)^i

def rate (C : Circuit signature L 1) (series : ℕ → Row C)
    (i : ℕ) := attenuate i / (1 + (series i).amount)

def baseSum (C : Circuit signature L 1) (series : ℕ → Row C)
    (k : ℕ) := ∑ i ∈ range k, rate C series i

def indexed (C : Circuit signature L 1) (series : ℕ → Row C)
    (k : ℕ) (w : Pins C) := ∑ i ∈ range k, rate C series i * (series i).atGate w

def kernelSum (C : Circuit signature L 1) (series : ℕ → Row C)
    (k : ℕ) := ∑ i ∈ range k, attenuate i * rate C series i

def moment (C : Circuit signature L 1) (series : ℕ → Row C)
    (k : ℕ) := baseSum C series k ^ 2 + ∑ w ∈ signals C, indexed C series k w ^ 2

lemma attenuate_pos (i : ℕ) : 0 < attenuate i := by unfold attenuate; positivity
lemma half (k : ℕ) : attenuate (k+1) = attenuate k / 2 := by
  rw [attenuate,attenuate,pow_succ]
  field_simp

lemma rate_pos : 0 < rate C series k :=
  div_pos (attenuate_pos _) (add_pos_of_pos_of_nonneg zero_lt_one (Row.amount_nonneg _))

lemma base_nonneg : 0 ≤ baseSum C series k := sum_nonneg fun _ _ => rate_pos.le

lemma kernel_nonneg : 0 ≤ kernelSum C series k :=
  sum_nonneg fun _ _ => mul_nonneg (attenuate_pos _).le rate_pos.le

lemma indexed_le : indexed C series k w ≤ baseSum C series k :=
  sum_le_sum fun i _ => mul_le_of_le_one_right rate_pos.le ((series i).upper w)

lemma rate_eq (C : Circuit signature L 1) (series : ℕ → Row C)
    (k : ℕ) : rate C series k * (1 + (series k).amount) = attenuate k :=
  div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one (Row.amount_nonneg _)).ne'

lemma kernel_eq (C : Circuit signature L 1) (series : ℕ → Row C)
    (k : ℕ) : kernelSum C series k =
      ∑ i ∈ range k, 1 / ((scale i:ℝ) * (1 + (series i).amount)) := by
  refine sum_congr rfl fun i _ => ?_
  have hd : 0 < 1 + (series i).amount := add_pos_of_pos_of_nonneg zero_lt_one (Row.amount_nonneg _)
  rw [rate,attenuate,scale_cast]
  field_simp


end QGCT.Quantum.SatTrail
