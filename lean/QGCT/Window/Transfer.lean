module

public import QGCT.Window.Sample

/-!
# Constant-margin transfer for ordinary and amortized complexity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

variable {T : Reading}

def Ordinary (T : Reading) (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, Witness T (tests n 2 (circuitBits n (n^d))) (F n) (Small (n^d))

def Amortized (T : Reading) (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, Witness T (tests n 2 (classExponent n (n^d))) (F n) (Cheap (n^d))

theorem smaller_budget (n s : ℕ) : reconstruction n 2 s ≤ reconstruction n (n+2) s := by
  have h : Game.samples 2 n ≤ Game.samples (n+2) n := by
    unfold Game.samples
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) _)

theorem ordinary_finite (h : reconstruction n 2 s < Moments.size f) :
    Witness balanced (tests n 2 (circuitBits n s)) f (Small s) := by
  rcases sample_or_vote (small_card n s) f with ⟨v,rfl⟩|h'
  · exact False.elim (h.not_ge (ensemble_bound v))
  exact h'

theorem amortized_finite (h : (reconstruction n 2 s : ℝ) < maximumPrice {f}) :
    Witness balanced (tests n 2 (classExponent n s)) f (Cheap s) := by
  rcases sample_or_vote (H := Cheap s) (class_card n s) f with ⟨v,rfl⟩|h'
  · exact False.elim (h.not_ge (batch_ensemble v))
  exact h'

theorem Reliable.ordinary_iff (ht : Reliable T) (F : Tables) :
    Ordinary T F ↔ ¬ PolynomiallyBounded (fun n => Moments.size (F n)) := by
  apply obstruction_iff _ (fun n s => Witness T (tests n 2 (circuitBits n s)) (F n) (Small s))
  · exact fun _ _ h => lt_of_not_ge (h.excludes ht (length_pos _ _))
  intro n s h
  exact (ordinary_finite ((smaller_budget n s).trans_lt h)).read ht (length_pos _ _)

theorem Reliable.amortized_iff (ht : Reliable T) (F : Tables) :
    Amortized T F ↔ ¬ PolynomiallyBounded (fun n => batchSize (F n)) := by
  apply obstruction_iff _ (fun n s => Witness T (tests n 2 (classExponent n s)) (F n) (Cheap s))
  · exact fun _ _ h => Nat.lt_ceil.mpr (lt_of_not_ge (h.excludes ht (length_pos _ _)))
  intro n s h
  exact (amortized_finite (Nat.lt_ceil.mp ((smaller_budget n s).trans_lt h))).read ht
    (length_pos _ _)

theorem Reliable.np_criterion (ht : Reliable T) :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description, Ordinary T D.language.slice := by
  rw [Moments.np_criterion]
  simp_rw [circuit_obstruction,ht.ordinary_iff]

theorem Reliable.separation (ht : Reliable T) {D : Description}
    (h : Ordinary T D.language.slice) : P encBits ≠ NP encBits :=
  implies_separation ((circuit_obstruction _).mpr ((ht.ordinary_iff _).mp h))

theorem Reliable.batch_separation (ht : Reliable T) {D : Description}
    (h : Amortized T D.language.slice) : P encBits ≠ NP encBits :=
  implies_separation ((batch_obstruction _).mpr ((ht.amortized_iff _).mp h)).circuit

theorem sample_polynomial {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => tests n 2 (circuitBits n (s n))) ∧
    PolynomiallyBounded (fun n => tests n 2 (classExponent n (s n))) := by
  have hc := circuitBits_poly hs
  have hb := classExponent_poly hs
  simp only [sample_size]
  constructor <;> fun_prop
end QGCT.Window
