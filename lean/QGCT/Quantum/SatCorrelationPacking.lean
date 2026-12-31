module

public import QGCT.Quantum.SatCorrelationMeasured

/-!
# Fractional odd translations retaining a full public transcript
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

variable {J : Type*} [Fintype J] {v : J → BitString n} {r : J → ℝ}
/-- A fractional packing of odd masks. The masks may overlap. -/
structure OddPacking (v : J → BitString n) (r : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ r j
  odd : ∀ j, parity n (v j) = true
  prices : ∀ i : Fin n, (∑ j, if v j i then r j else 0) ≤ 1

/-- Keep just those translated pairs on which all public values agree.
The surviving masks can vary from one input to the next. -/
def translated (θ : BitString n → I) (v : J → BitString n) (r : J → ℝ)
    (x y : BitString n) :=
  ∑ j, if y = x + v j ∧ θ x = θ y then r j else 0

lemma translate_symm (x y d : BitString n) : y = x + d ↔ x = y + d := by
  constructor
  · intro h;rw [h];funext i;simp [Bool.add_eq_xor]
  intro h;rw [h];funext i;simp [Bool.add_eq_xor]

lemma translated_sum (θ : BitString n → I) (v : J → BitString n) (r : J → ℝ)
    (x : BitString n) (F : BitString n → ℝ) :
    (∑ y, translated θ v r x y * F y) =
      ∑ j, if θ x = θ (x+v j) then r j * F (x+v j) else 0 := by
  simp only [translated,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (x+v j)]
  · simp
  · intro y _ hy
    simp [hy]
  simp

theorem OddPacking.residual (hr : OddPacking v r) (θ : BitString n → I) :
    Residual (translated θ v r) θ (parity n) := by
  have witness (x y : BitString n) (h : translated θ v r x y ≠ 0) :
      ∃ j, y = x+v j ∧ θ x = θ y := by
    by_contra! he
    exact h (sum_eq_zero fun j _ => ite_eq_right fun a => he j a.1 a.2)
  refine ⟨⟨fun _ _ => sum_nonneg (fun j _ => by split; exact hr.nonneg j;exact le_rfl),
    ?_,?_⟩,?_,?_⟩
  · intro x y
    refine sum_congr rfl fun j _ => ?_
    simp only [translate_symm x y (v j),eq_comm (a:=θ x)]
  · intro x i
    have he := translated_sum θ v r x (fun y => if x i ≠ y i then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at he
    rw [addressIncidence]
    simp only [id,he]
    refine le_trans (sum_le_sum fun j _ => ?_) (hr.prices i)
    cases hv : v j i <;> simp [Bool.add_eq_xor,hv]
    split
    · exact le_rfl
    exact hr.nonneg _
  · intro x y h
    obtain ⟨_,_,h⟩ := witness x y h
    exact h
  intro x y h
  obtain ⟨j,rfl,_⟩ := witness x y h
  simp [parity_sum,hr.odd]

end QGCT.Quantum.SatCorrelation
