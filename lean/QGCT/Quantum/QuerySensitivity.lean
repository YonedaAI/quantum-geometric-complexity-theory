module

public import QGCT.Quantum.QueryBits
public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost

/-!
# Original input bits, sensitive blocks and shared Boolean circuits

The oracle now reads an actual `n`-bit input. The Boolean function is fixed,
and the start, free gates and measurement are common to all its inputs.
Disjoint sensitive blocks give a query lower bound. Independently, the input
support of a De Morgan DAG certifies its output. This gives a stronger linear
circuit bound from the same combinatorial measure.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.Circuits Cslib.Circuits.Boolean
open Finset

namespace QGCT.Quantum

variable {n : ℕ} {Z : Type*} [Fintype Z]

/-- A coherent bit-query algorithm. Its parameters are independent of the input. -/
structure BitAlgorithm (n : ℕ) (Z : Type*) [Fintype Z] where
  start : QuerySpace (Fin n) Z
  start_unit : ‖start‖ = 1
  gates : ℕ → QuerySpace (Fin n) Z ≃ₗᵢ[ℂ] QuerySpace (Fin n) Z
  effect : Module.End ℂ (QuerySpace (Fin n) Z)
  symmetric : effect.IsSymmetric
  bounded : IsEffect effect

namespace BitAlgorithm

/-- Acceptance after `T` queries to the original input. -/
def accept (B : BitAlgorithm n Z) (T : ℕ) (x : BitString n) : ℝ :=
  prob B.effect (queryRun B.start B.gates (bitOracle Z x) T)

/-- Worst-case conditional error at most one third. -/
def Computes (B : BitAlgorithm n Z) (T : ℕ) (f : BooleanFunction n) : Prop :=
  ∀ x, if f x then 2 / 3 ≤ B.accept T x else B.accept T x ≤ 1 / 3

lemma Computes.gap {B : BitAlgorithm n Z} {T : ℕ} {f : BooleanFunction n}
    (h : B.Computes T f) {x y : BitString n} (hne : f y ≠ f x) :
    1 / 3 ≤ |B.accept T x - B.accept T y| := by
  have hx := h x
  have hy := h y
  cases hfx : f x <;> cases hfy : f y <;> simp [hfx, hfy] at hx hy hne
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

/-- Each sensitive block supplies one alternative input. Pairwise disjointness
allows each query address to be charged to at most one such alternative. -/
theorem Computes.sensitive_family {B : BitAlgorithm n Z} {T : ℕ} {f : BooleanFunction n}
    (h : B.Computes T f) {x : BitString n} {F : Finset (Block n)}
    (hF : IsSensitiveFamily f x F) : F.card ≤ 36 * T ^ 2 := by
  let y (b : F) := flipBlock b.val x
  have hr (a : Fin n) : (univ.filter fun b : F => x a ≠ y b a).card ≤ 1 := by
    have hmem (b : F) (hb : x a ≠ y b a) : a ∈ b.val := by
      by_contra ha
      exact hb (flipBlock_apply_of_notMem ha).symm
    apply card_le_one.mpr
    intro b hb c hc
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hF.2 b.property c.property hne)
      (hmem b (mem_filter.mp hb).2) (hmem c (mem_filter.mp hc).2)
  have hg (b : F) : 1 / 3 ≤ |B.accept T x - B.accept T (y b)| :=
    h.gap (hF.1 b.val b.property)
  simpa only [Fintype.card_coe, mul_one] using bit_query_count_lower_bound B.start B.start_unit
    B.gates x y 1 hr T B.effect B.bounded hg

/-- Bounded-error quantum queries lower-bound rule for CSLib block sensitivity. -/
theorem Computes.blockSensitivity_le {B : BitAlgorithm n Z} {T : ℕ} {f : BooleanFunction n}
    (h : B.Computes T f) : blockSensitivity f ≤ 36 * T ^ 2 := by
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  exact fun _ hF => h.sensitive_family (mem_sensitiveFamilies.mp hF)

theorem Computes.sensitivity_le {B : BitAlgorithm n Z} {T : ℕ} {f : BooleanFunction n}
    (h : B.Computes T f) : sensitivity f ≤ 36 * T ^ 2 :=
  (sensitivity_le_blockSensitivity f).trans h.blockSensitivity_le

end BitAlgorithm

/-- Every supporting input set of a circuit is a certificate at every point. -/
theorem certificateComplexity_le_inputSupport (f : BooleanFunction n)
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f)) :
    certificateComplexity f ≤ c.inputSupport.card := by
  apply Finset.sup_le
  intro x _
  apply certificateComplexityAt_le
  intro y hy
  exact congrFun (hc.dependsOn (x := y) (y := x) hy) 0

/-- A lower bound on the minimum size of unrestricted shared De Morgan DAGs.
It counts one extra free input because an output may be a bare input wire. -/
theorem certificateComplexity_le_one_add_complexity (f : BooleanFunction n) :
    certificateComplexity f ≤ 1 + complexity interpretation (single f) := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single f)
  rw [← hs]
  exact (certificateComplexity_le_inputSupport f c hc).trans
    (c.card_inputSupport_le_cost_binaryCost.trans (Nat.add_le_add_left c.program.cost_binaryCost_le 1))

theorem blockSensitivity_le_one_add_complexity (f : BooleanFunction n) :
    blockSensitivity f ≤ 1 + complexity interpretation (single f) :=
  (blockSensitivity_le_certificateComplexity f).trans (certificateComplexity_le_one_add_complexity f)

/-- The same classical sensitivity certificate lower-bounds both resources.
This inference uses the *input* function, not a verifier truth table. -/
theorem sensitive_input_bounds (B : BitAlgorithm n Z) (T : ℕ) (f : BooleanFunction n)
    (h : B.Computes T f) (x : BitString n) :
    sensitivityAt f x ≤ min (36 * T ^ 2) (1 + complexity interpretation (single f)) :=
  (sensitivityAt_le_sensitivity f x).trans ((sensitivity_le_blockSensitivity f).trans
    (le_min h.blockSensitivity_le (blockSensitivity_le_one_add_complexity f)))

end QGCT.Quantum
