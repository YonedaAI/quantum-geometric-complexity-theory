module

public import QGCT.Quantum.SatWeaveSpectrum

/-!
# Semantic price after fixing any of the prescribed tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

abbrev Signal (Ω : Type) := Ω → Bool

def Knows {Ω : Type} (A : Finset (Signal Ω)) (f : Signal Ω) :=
  ∀ x y, (∀ g ∈ A, g x = g y) → f x = f y

def applyOp {Ω : Type} (op : signature.Op) (v : Fin (signature.Arity op) → Signal Ω) :
    Signal Ω := fun x => interpretation op (fun i => v i x)

/-- A semantic cost of single bits. Constants are free and the cost is
subadditive under each elementary Boolean gate. -/
structure Gauge (Ω : Type) where
  price : Signal Ω → ℕ
  constant : ∀ c : Bool, price (fun _ => c) = 0
  gate : ∀ (op : signature.Op) (v : Fin (signature.Arity op) → Signal Ω),
    price (applyOp op v) ≤ ∑ i, price (v i)

abbrev Domain (b m : ℕ) := BitString (2^b + b*m)

def fix (h : BooleanFunction b) (y : BitString (b*m)) : Domain b m :=
  Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) y

def conditioned (m : ℕ) (H : Finset (BooleanFunction b)) (f : Signal (Domain b m)) :=
  H.sup fun h => formulaSize (f ∘ fix h)

lemma conditioned_le {H : Finset (BooleanFunction b)} {f : Signal (Domain b m)} :
    conditioned m H f ≤ k ↔ ∀ h ∈ H, formulaSize (f ∘ fix h) ≤ k :=
  Finset.sup_le_iff

lemma formula_const (n : ℕ) (c : Bool) :
    formulaSize (fun _ : BitString n => c) = 0 :=
  Nat.eq_zero_of_le_zero ((formulaSize_le (F:=.const c) (fun _ => rfl)).trans_eq
    (Formula.leafSize_const _))

lemma formula_gate (op : signature.Op) (v : Fin (signature.Arity op) → BooleanFunction n) :
    formulaSize (applyOp op v) ≤ ∑ i, formulaSize (v i) := by
  choose F hF hf using fun i => exists_computes_leafSize_eq (v i)
  have he : (Formula.gate op F).Computes interpretation (applyOp op v) := by
    intro x
    rw [Formula.eval_gate]
    exact congrArg (interpretation op) (funext fun i => hF i x)
  exact (formulaSize_le he).trans_eq (by rw [Formula.leafSize_gate];exact sum_congr rfl (fun i _ => hf i))

def measure (m : ℕ) (H : Finset (BooleanFunction b)) : Gauge (Domain b m) where
  price := conditioned m H
  constant c := Nat.eq_zero_of_le_zero (conditioned_le.mpr (fun _ _ => (formula_const _ c).le))
  gate op v := conditioned_le.mpr fun t ht =>
    (formula_gate op (fun i => v i ∘ fix t)).trans (sum_le_sum fun i _ =>
      conditioned_le.mp (le_refl (conditioned m H (v i))) t ht)

lemma fix_projection (h : BooleanFunction b) : Projection (fix (m:=m) h) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact .inl ⟨_,fun x => by rw [fix,Fin.append_left]⟩
  intro j
  exact .inr ⟨j,fun x => by rw [fix,Fin.append_right]⟩

lemma measured_input (H : Finset (BooleanFunction b)) (e : Domain b m → BitString L)
    (hp : Projection e) (i : Fin L) :
    (measure m H).price (fun x => e x i) ≤ 1 := by
  refine conditioned_le.mpr fun t _ => ?_
  obtain ⟨F,hF,he⟩ := input_formula hp i
  have h : F.Computes interpretation (fun x => e x i) := he
  have hu : inputCost e i ≤ 1 := by unfold inputCost;split <;> decide
  exact (formula_monotone (fix_projection t) (fun _ => rfl)).trans
    ((formulaSize_le h).trans (hF.trans hu))

end QGCT.Quantum.SatWeave
