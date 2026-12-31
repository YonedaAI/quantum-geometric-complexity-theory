module

public import QGCT.Quantum.QuerySubspaces
public import QGCT.Quantum.Singleton

/-!
# Boolean XOR queries with an arbitrary workspace

An address, workspace label and target bit are retained. A single query flips
the target exactly when the addressed *input bit* is true. There is no bound
on the dimension of the finite workspace, and interleaved unitaries may mix
all three registers.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum

/-- Basis labels are `((address, workspace), target)`. -/
abbrev QuerySpace (X Z : Type*) := EuclideanSpace ℂ ((X × Z) × Bool)

variable {X Z I : Type*} [Fintype X] [Fintype Z] [Fintype I]

/-- The usual reversible XOR oracle, acting as the identity on workspace labels. -/
def bitOracle (Z : Type*) [Fintype Z] (f : X → Bool) :
    QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z :=
  flagUnitary fun u : X × Z => f u.1

@[simp] lemma bitOracle_apply (f : X → Bool) (v : QuerySpace X Z) (a : X) (z : Z) (b : Bool) :
    bitOracle Z f v ((a, z), b) = v ((a, z), b ^^ f a) := rfl

/-- Coordinates on which two XOR oracles might differ. -/
def differenceProjection (Z : Type*) (f g : X → Bool) : Module.End ℂ (QuerySpace X Z) :=
  select fun u : (X × Z) × Bool => decide (f u.1.1 ≠ g u.1.1)

omit [Fintype I] in
theorem bitOracle_supported (Z : Type*) [Fintype Z] (f : X → Bool) (g : I → X → Bool) :
    SupportedDifferences (bitOracle Z f) (fun i => bitOracle Z (g i))
      (fun i => differenceProjection Z f (g i)) := by
  intro i v
  apply PiLp.ext
  rintro ⟨⟨a, z⟩, b⟩
  by_cases h : f a = g i a
  · rw [bitOracle_apply, bitOracle_apply, h]
  · simp [differenceProjection, h]

/-- Total weight of alternatives changing the bit at an address. -/
def addressIncidence (w : I → ℝ) (f : X → Bool) (g : I → X → Bool) (a : X) : ℝ :=
  ∑ i, if f a ≠ g i a then w i else 0

/-- The weighted query mass is the expectation of address incidence under
the reference state's squared coordinate amplitudes. -/
theorem weighted_difference_mass (w : I → ℝ) (f : X → Bool) (g : I → X → Bool)
    (v : QuerySpace X Z) :
    ∑ i, w i * ‖differenceProjection Z f (g i) v‖ ^ 2 =
      ∑ u : (X × Z) × Bool, addressIncidence w f g u.1.1 * ‖v u‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [addressIncidence, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f u.1.1 = g i u.1.1 <;> simp [differenceProjection, h]

/-- A weighted bound valid for arbitrary, possibly overlapping differences. -/
theorem bitOracle_budget (Z : Type*) [Fintype Z] (f : X → Bool) (g : I → X → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (κ : ℝ)
    (hκ : ∀ a, addressIncidence w f g a ≤ κ) :
    QueryBudget (bitOracle Z f) (fun i => bitOracle Z (g i)) w κ := by
  apply queryBudget_of_projections _ _ _ (bitOracle_supported Z f g) w hw κ
  intro v hv
  rw [weighted_difference_mass]
  calc
    _ ≤ ∑ u : (X × Z) × Bool, κ * ‖v u‖ ^ 2 :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hκ u.1.1) (sq_nonneg _)
    _ = κ := by rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, hv, one_pow, mul_one]

/-- A counting bound for any family of alternatives that change each input
coordinate at most `r` times. The reference input can be arbitrary. -/
theorem bit_query_count_lower_bound (v : QuerySpace X Z) (hv : ‖v‖ = 1)
    (U : ℕ → QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z)
    (f : X → Bool) (g : I → X → Bool) (r : ℕ)
    (hr : ∀ a, (univ.filter fun i => f a ≠ g i a).card ≤ r)
    (T : ℕ) (A : Module.End ℂ (QuerySpace X Z)) (hA : IsEffect A)
    (hgap : ∀ i, 1 / 3 ≤ |prob A (queryRun v U (bitOracle Z f) T) -
      prob A (queryRun v U (bitOracle Z (g i)) T)|) :
    Fintype.card I ≤ 36 * T ^ 2 * r := by
  apply query_count_lower_bound v hv U (bitOracle Z f) (fun i => bitOracle Z (g i)) r _ T A hA hgap
  apply bitOracle_budget Z f g (fun _ => 1) (fun _ => zero_le_one)
  intro a
  rw [addressIncidence, sum_boole]
  exact_mod_cast hr a

/-- Unstructured search with coherent XOR access, including a general workspace.
A single choice of state, gates and measurement serves all possible marks. -/
theorem singleton_query_lower_bound [DecidableEq X] (v : QuerySpace X Z) (hv : ‖v‖ = 1)
    (U : ℕ → QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z)
    (T : ℕ) (A : Module.End ℂ (QuerySpace X Z)) (hA : IsEffect A)
    (h₀ : 2 / 3 ≤ prob A (queryRun v U (bitOracle Z (fun _ => false)) T))
    (hi : ∀ i : X, prob A (queryRun v U (bitOracle Z (marked i)) T) ≤ 1 / 3) :
    Fintype.card X ≤ 36 * T ^ 2 := by
  have hr (a : X) : (univ.filter fun i => false ≠ marked i a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp [marked] at hi hj
    exact hi.symm.trans hj
  have hg (i : X) :
      1 / 3 ≤ |prob A (queryRun v U (bitOracle Z (fun _ => false)) T) -
        prob A (queryRun v U (bitOracle Z (marked i)) T)| :=
    le_trans (by linarith only [h₀, hi i]) (le_abs_self _)
  simpa only [mul_one] using
    bit_query_count_lower_bound v hv U (fun _ => false) marked 1 hr T A hA hg

/-- A witness selects a legal preparation. This keeps the verifier's private
ancillas under its control, while allowing an arbitrary witness type, including
unit vectors of any finite dimension. Soundness is applied to the same witness
picked by completeness. -/
theorem singleton_verification_lower_bound [DecidableEq X] {Witness : Type*}
    (prepare : Witness → QuerySpace X Z) (hp : ∀ w, ‖prepare w‖ = 1)
    (U : ℕ → QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z)
    (T : ℕ) (A : Module.End ℂ (QuerySpace X Z)) (hA : IsEffect A)
    (h₀ : ∃ w, 2 / 3 ≤ prob A (queryRun (prepare w) U (bitOracle Z (fun _ => false)) T))
    (hi : ∀ (i : X) w,
      prob A (queryRun (prepare w) U (bitOracle Z (marked i)) T) ≤ 1 / 3) :
    Fintype.card X ≤ 36 * T ^ 2 := by
  obtain ⟨w, h⟩ := h₀
  exact singleton_query_lower_bound (prepare w) (hp w) U T A hA h (fun i => hi i w)

/-- When oracle addresses are `m`-bit witnesses, the bound is exponential
in `m`. This counts queries to a truth table, not gates evaluating a description. -/
theorem bitstring_query_lower_bound (m : ℕ) (v : QuerySpace (Fin m → Bool) Z) (hv : ‖v‖ = 1)
    (U : ℕ → QuerySpace (Fin m → Bool) Z ≃ₗᵢ[ℂ] QuerySpace (Fin m → Bool) Z)
    (T : ℕ) (A : Module.End ℂ (QuerySpace (Fin m → Bool) Z)) (hA : IsEffect A)
    (h₀ : 2 / 3 ≤ prob A (queryRun v U (bitOracle Z (fun _ => false)) T))
    (hi : ∀ i : Fin m → Bool, prob A (queryRun v U (bitOracle Z (marked i)) T) ≤ 1 / 3) :
    2 ^ m ≤ 36 * T ^ 2 := by
  simpa [Fintype.card_fun] using singleton_query_lower_bound v hv U T A hA h₀ hi

end QGCT.Quantum
