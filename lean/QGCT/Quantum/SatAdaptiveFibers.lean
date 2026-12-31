module

public import QGCT.Quantum.SatAdaptiveCascade

/-!
# Information and decoding deficits conditional on the public input
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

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

open SatConditional Cslib.Quantum

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}
    {lo hi : ℝ}

variable [Fintype I]

/-- Conditional Holevo information in bits. -/
def knowledge (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ) (θ : BitString n → I) :=
  (∑ i, chi ρ p (block θ i)) / energy p univ

lemma knowledge_nonneg (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (θ : BitString n → I) : 0 ≤ knowledge ρ p θ :=
  div_nonneg (sum_nonneg fun _ _ => chi_nonneg hρ _ _) (energy_nonneg _ _)

/-- Expected sum of positive deficits. Every gate and input may have a
different recovery probability. -/
def shortfall (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (lo hi : ℝ) (p : BitString n → ℝ) (P : Finset (Pins C)) :=
  total C e ρ decoder lo hi p P univ / energy p univ

lemma shortfall_nonneg : 0 ≤ shortfall C e ρ decoder lo hi p P :=
  div_nonneg total_nonneg (energy_nonneg _ _)

lemma potential_sum (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (lo hi : ℝ) (p : BitString n → ℝ) (P : Finset (Pins C)) (θ : BitString n → I) :
    (∑ i, potential C e ρ decoder lo hi p P (block θ i)) / energy p univ =
      2 * Real.log 2 * knowledge ρ p θ + 8 * (hi-lo) * shortfall C e ρ decoder lo hi p P := by
  have he : ∑ i, total C e ρ decoder lo hi p P (block θ i) =
      total C e ρ decoder lo hi p P univ := by
    unfold total debt
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_fiberwise univ θ _
  simp only [potential,sum_add_distrib,← mul_sum,he,add_div,mul_div_assoc,knowledge,shortfall]

omit [Fintype I] in
lemma aggregate {f : BitString n → K} {δ : ℝ} {J : Finset (BitString n) → ℝ}
    (hn : ∀ A, 0 ≤ J A)
    (hf : ∀ i, (δ * changed W f (block θ i))^2 ≤ bill C e R P θ p (block θ i) * J (block θ i))
    (S : Finset I) :
    (δ * ∑ i ∈ S, changed W f (block θ i))^2 ≤
      (∑ i ∈ S, bill C e R P θ p (block θ i)) * (∑ i ∈ S, J (block θ i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi,mul_add]
    exact sq_add bill_nonneg (sum_nonneg fun _ _ => bill_nonneg)
      (hn _) (sum_nonneg fun _ _ => hn _) (hf i) ih

/-- Any signed witness satisfying the raw-address rectangle bounds is
valid. Conditional states need not be pure or faithfully decodable. -/
theorem recovery (hw : Witness W p) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hg : lo ≤ hi)
    (hc : Adaptive C e R θ decoder) (hs : P ⊆ R) (hz : Determines C e R P θ) :
    ((hi-lo) * crossingMass W p (record C e R) θ)^2 ≤ expected C e R P θ p *
      (2 * Real.log 2 * knowledge ρ p θ + 8 * (hi-lo) * shortfall C e ρ decoder lo hi p P) := by
  have he (i) := cascade hw hp hρ hg hc hs
    (hz.frozen i) (fun _ hx _ hy => (mem_block.mp hx).trans (mem_block.mp hy).symm)
  have hu := aggregate (J:=potential C e ρ decoder lo hi p P)
    (fun _ => potential_nonneg hρ hg) he univ
  rw [bill_fibers] at hu
  rw [← potential_sum,crossingMass,expected,← mul_div_assoc,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)


end QGCT.Quantum.SatAdaptive
