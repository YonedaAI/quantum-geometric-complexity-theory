module

public import QGCT.Quantum.SatConditionalRecord

/-!
# Conditional costs for arbitrary side information and real amplitudes
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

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
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable [Fintype I]
/-- Conditional Shannon information under the distribution proportional
to p². The ratio is set to zero at the zero vector. -/
def fresh (p : BitString n → ℝ) (ρ : BitString n → K) (θ : BitString n → I) :=
  (∑ i, information p ρ (block θ i)) / energy p univ

/-- Weighted crossing mass inside the public fibers divided by the same
normalization. This quantity may have either sign. -/
def crossingMass (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ)
    (ρ : BitString n → K) (θ : BitString n → I) :=
  (∑ i, changed W ρ (block θ i)) / energy p univ

@[simp] lemma fresh_ones (ρ : BitString n → K) (θ : BitString n → I) :
    fresh (fun _ => 1) ρ θ = conditional ρ θ := by simp [fresh,conditional,energy]

lemma fresh_nonneg (p : BitString n → ℝ) (ρ : BitString n → K) (θ : BitString n → I) :
    0 ≤ fresh p ρ θ :=
  div_nonneg (sum_nonneg fun _ _ => information_nonneg _ _ _) (energy_nonneg _ _)

lemma energies (p : BitString n → ℝ) (θ : BitString n → I) :
    ∑ i, energy p (block θ i) = energy p univ := sum_fiberwise univ θ _


/-- Expected minimum segment costs, conditional on earlier observations.
Each observation can have a different minimizer on each of its fibers. -/
def expected (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R P : Finset (Pins C)) (θ : BitString n → I) (p : BitString n → ℝ) :=
  bill C e R P θ p univ / energy p univ

omit [Fintype I] in
lemma expected_nonneg : 0 ≤ expected C e R P θ p :=
  div_nonneg bill_nonneg (energy_nonneg _ _)

omit [Fintype I] in
lemma expected_le (hp : Projection e) (R P : Finset (Pins C)) (θ : BitString n → I)
    (p : BitString n → ℝ) : expected C e R P θ p ≤ (∑ w ∈ P, cost C e R w : ℕ) := by
  rcases (energy_nonneg p univ).eq_or_lt with h|h
  · simp only [expected,← h,div_zero]
    positivity
  exact (div_le_iff₀ h).mpr (bill_le hp _ _ _ _ _)

lemma bill_fibers (C : Circuit signature L 1) (R P : Finset (Pins C))
    (e : BitString n → BitString L) (θ : BitString n → I) (p : BitString n → ℝ) :
    ∑ i, bill C e R P θ p (block θ i) = bill C e R P θ p univ := by
  unfold bill
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_fiberwise univ θ _

omit [Fintype I] in
lemma combine {measure : Finset (BitString n) → ℝ} (hm : ∀ A, 0 ≤ measure A)
    (hf : ∀ i, changed W ρ (block θ i) ^ 2 ≤
    bill C e R P θ p (block θ i) * measure (block θ i)) (s : Finset I) :
    (∑ i ∈ s, changed W ρ (block θ i)) ^ 2 ≤
      (∑ i ∈ s, bill C e R P θ p (block θ i)) * (∑ i ∈ s, measure (block θ i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact sq_add bill_nonneg (sum_nonneg fun _ _ => bill_nonneg)
      (hm _) (sum_nonneg fun _ _ => hm _)
      (hf i) ih


/-- Expected total square error for forecasting the ±1 signals. -/
def risk (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (f : Pins C → BitString n → ℝ) (p : BitString n → ℝ) :=
  loss C e P f p univ / energy p univ

omit [Fintype I] in
lemma risk_nonneg {f : Pins C → BitString n → ℝ} : 0 ≤ risk C e P f p :=
  div_nonneg loss_nonneg (energy_nonneg _ _)

lemma loss_fibers (C : Circuit signature L 1) (P : Finset (Pins C))
    (e : BitString n → BitString L) (θ : BitString n → I) (p : BitString n → ℝ)
    (f : Pins C → BitString n → ℝ) :
    ∑ i, loss C e P f p (block θ i) = loss C e P f p univ := by
  unfold loss residual
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_fiberwise univ θ _

theorem Witness.predict (hw : Witness W p) (hp : Projection e)
    {f : Pins C → BitString n → ℝ} (hc : Causal C e R θ f)
    (hs : P ⊆ R) (hz : Determines C e R P θ) :
    crossingMass W p (record C e R) θ ^ 2 ≤ expected C e R P θ p * risk C e P f p := by
  have he (i) := hw.charged hp hc hs
    (hz.frozen i) (fun _ hx _ hy => (mem_block.mp hx).trans (mem_block.mp hy).symm)
  have hu := combine (measure:=loss C e P f p) (fun _ => loss_nonneg) (fun i => (he i).2.2) univ
  rw [bill_fibers,loss_fibers] at hu
  rw [crossingMass,expected,risk,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)

theorem Witness.adaptive (hw : Witness W p) (hp : Projection e)
    (hs : P ⊆ R) (hz : Determines C e R P θ) :
    crossingMass W p (record C e R) θ ^ 2 ≤
      expected C e R P θ p * fresh p (record C e R) θ ∧
    fresh p (record C e R) θ ≤ P.card := by
  have he (i) := hw.charged (θ:=θ) (f:=fun _ _ => 0) hp (fun _ _ _ _ _ => rfl) hs
    (hz.frozen i) (fun _ hx _ hy => (mem_block.mp hx).trans (mem_block.mp hy).symm)
  constructor
  · have hu := combine (information_nonneg p (record C e R)) (fun i => (he i).1) univ
    rw [bill_fibers] at hu
    rw [crossingMass,expected,fresh,div_pow,div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right hu (sq_nonneg _)
  rcases (energy_nonneg p univ).eq_or_lt with h|h
  · simp [fresh,← h]
  rw [fresh,div_le_iff₀ h]
  exact (sum_le_sum fun i _ => (he i).2.1).trans_eq (by rw [← mul_sum,energies])

theorem Witness.forecast (hw : Witness W p) (hp : Projection e)
    {f : Pins C → BitString n → ℝ} (hc : Causal C e R θ f)
    (hs : P ⊆ R) (hz : Determines C e R P θ) :
    crossingMass W p (record C e R) θ ^ 2 ≤
      expected C e R P θ p * min (fresh p (record C e R) θ) (risk C e P f p) := by
  rw [mul_min_of_nonneg _ _ expected_nonneg]
  exact le_min (hw.adaptive hp hs hz).1 (hw.predict hp hc hs hz)

theorem Witness.conditional (hw : Witness W p) (hp : Projection e)
    (hs : P ⊆ R) (hz : Determines C e R P θ) :
    crossingMass W p (record C e R) θ ^ 2 ≤
      (∑ w ∈ P, cost C e R w : ℕ) * fresh p (record C e R) θ ∧
    fresh p (record C e R) θ ≤ P.card := by
  obtain ⟨hu,h⟩ := hw.adaptive hp hs hz
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (expected_le hp _ _ _ _) (fresh_nonneg _ _ _)),h⟩

theorem Witness.shared (hw : Witness W p) (hp : Projection e)
    (C : Circuit signature L 1) (θ : BitString n → I) :
    crossingMass W p (record C e (roots C)) θ ^ 2 ≤
      reads C e * fresh p (record C e (roots C)) θ :=
  (hw.conditional (C:=C) (θ:=θ) hp Subset.rfl (fun _ h he => (he h).elim)).1.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (roots_cost _ _)) (fresh_nonneg _ _ _))

end QGCT.Quantum.SatConditional
