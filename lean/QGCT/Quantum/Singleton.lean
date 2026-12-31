module

public import QGCT.Quantum.Optimal

/-!
# Known and hidden singleton witnesses

The order of quantifiers matters. For a known pair the effect can depend on
the marked witness. In the hidden case one effect must work for every mark.
The latter has an exact finite-size minimax formula obtained from the centroid.
-/

@[expose] public section

noncomputable section

open Cslib.Quantum (POVM)
open Finset

namespace QGCT.Quantum

/-- Overlap of the zero state with any singleton after `k` copies. -/
def singletonOverlap (N k : ℕ) : ℝ := (1 - 1 / (N : ℝ)) ^ k

/-- Squared norm of the mean over all singleton states, including the diagonal. -/
def singletonHeight (N k : ℕ) : ℝ :=
  (1 + ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k) / N

/-- Exact minimax error when the marked witness is hidden. -/
def hiddenRisk (N k : ℕ) : ℝ :=
  let r := singletonOverlap N k
  let h := singletonHeight N k
  r ^ 2 / (1 + h + 2 * Real.sqrt (h - r ^ 2))

variable {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]

/-- Predicate accepting the single witness `z`. -/
def marked (z w : W) : Bool := decide (w = z)

omit [Nonempty W] in
@[simp] lemma accepting_marked (z : W) : accepting (marked z) = {z} := by
  ext w
  simp [accepting, marked]

lemma inner_reject_marked (k : ℕ) (z : W) :
    inner ℂ (copies k (fun _ => false)) (copies k (marked z)) =
      (singletonOverlap (Fintype.card W) k : ℂ) := by
  rw [inner_reject_copies, accepting_marked, card_singleton, Nat.cast_one]
  rfl

/-- Exact risk for a fixed, known singleton. -/
theorem known_singleton_minimax_iff (k : ℕ) (z : W) (ε : ℝ) :
    (∃ M : POVM Bool (Fin k → W × Bool),
      1 - M.prob (copies k (fun _ => false)) true ≤ ε ∧
        M.prob (copies k (marked z)) true ≤ ε) ↔
      (1 - Real.sqrt (1 - singletonOverlap (Fintype.card W) k ^ 2)) / 2 ≤ ε := by
  rw [pair_minimax_iff _ _ (copies_unit _ _) (copies_unit _ _), inner_reject_marked,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [Nonempty W] in
lemma marked_disagreement (i j : W) (hij : i ≠ j) :
    disagreement (fun _ => (Fintype.card W : ℝ)⁻¹) (marked i) (marked j) =
      2 / Fintype.card W := by
  let q := (Fintype.card W : ℝ)⁻¹
  calc
    _ = ∑ w, ((if w = i then q else 0) + (if w = j then q else 0)) := by
      refine sum_congr rfl fun w _ => ?_
      by_cases hi : w = i
      · subst w
        simp [marked, hij, q]
      · by_cases hj : w = j
        · subst w
          simp [marked, hi, q]
        · simp [marked, hi, hj]
    _ = _ := by rw [sum_add_distrib]; simp [div_eq_mul_inv, two_mul, q]

lemma inner_marked_copies (k : ℕ) (i j : W) :
    inner ℂ (copies k (marked i)) (copies k (marked j)) =
      if i = j then 1 else (((1 - 2 / (Fintype.card W : ℝ)) ^ k : ℝ) : ℂ) := by
  by_cases hij : i = j
  · subst i
    simp [inner_self_eq_norm_sq_to_K, copies_unit]
  have hn : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ite_eq_right hij, copies, copies, inner_tensorPowerState, verifierState, verifierState,
    inner_eq_one_sub_disagreement _ (fun _ => by positivity) (by simp [hn]),
    marked_disagreement i j hij, Complex.ofReal_pow]

/-- Uniform weights for the reference distribution over possible hidden marks. -/
def uniformMass (W : Type*) [Fintype W] (_ : W) : ℝ := (Fintype.card W : ℝ)⁻¹

omit [DecidableEq W] in
theorem uniformMass_sum : ∑ z : W, uniformMass W z = 1 := by
  have hn : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformMass, hn]

/-- Each alternative has its own `k` copies. The mean is taken *after* forming
the tensor powers, so the mark is common to all copies. -/
def singletonMean (W : Type*) [Fintype W] [DecidableEq W] (k : ℕ) :
    EuclideanSpace ℂ (Fin k → W × Bool) :=
  centroid (uniformMass W) (fun z => copies k (marked z))

omit [DecidableEq W] in
private lemma inner_centroid_constant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a : H) (y : W → H) (c : ℂ) (h : ∀ z, inner ℂ a (y z) = c) :
    inner ℂ a (centroid (uniformMass W) y) = c := by
  rw [inner_centroid_right]
  simp_rw [h]
  rw [← sum_mul, ← Complex.ofReal_sum, uniformMass_sum, Complex.ofReal_one, one_mul]

lemma inner_reject_singletonMean (k : ℕ) :
    inner ℂ (copies k (fun _ : W => false)) (singletonMean W k) =
      (singletonOverlap (Fintype.card W) k : ℂ) :=
  inner_centroid_constant _ _ _ (inner_reject_marked k)

lemma inner_singletonMean_marked (k : ℕ) (z : W) :
    inner ℂ (singletonMean W k) (copies k (marked z)) =
      (singletonHeight (Fintype.card W) k : ℂ) := by
  let q : ℝ := (1 - 2 / (Fintype.card W : ℝ)) ^ k
  have hs : ∑ i, (if i = z then (1 : ℂ) else (q : ℂ)) =
      1 + ((Fintype.card W : ℂ) - 1) * (q : ℂ) := by
    calc
      _ = ∑ i, ((if i = z then 1 - (q : ℂ) else 0) + (q : ℂ)) := by
        refine sum_congr rfl fun i _ => ?_
        split <;> simp
      _ = _ := by rw [sum_add_distrib]; simp; ring
  rw [singletonMean, inner_centroid_left]
  simp_rw [inner_marked_copies, uniformMass]
  rw [← mul_sum, hs]
  unfold singletonHeight
  push_cast
  unfold q
  push_cast
  ring

lemma inner_singletonMean_self (k : ℕ) :
    inner ℂ (singletonMean W k) (singletonMean W k) =
      (singletonHeight (Fintype.card W) k : ℂ) :=
  inner_centroid_constant _ _ _ (inner_singletonMean_marked k)

lemma singletonMean_norm_sq (k : ℕ) :
    ‖singletonMean W k‖ ^ 2 = singletonHeight (Fintype.card W) k := by
  have h := congrArg Complex.re (inner_singletonMean_self (W := W) k)
  change prob 1 (singletonMean W k) = _ at h
  rw [prob_one] at h
  exact h

lemma centroidRisk_singletonMean (k : ℕ) :
    centroidRisk (copies k (fun _ : W => false)) (singletonMean W k) =
      hiddenRisk (Fintype.card W) k := by
  have hs := residual_sq _ (singletonMean W k) (copies_unit k (fun _ : W => false))
  rw [singletonMean_norm_sq, inner_reject_singletonMean, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hs
  rw [centroidRisk, singletonMean_norm_sq, inner_reject_singletonMean,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold hiddenRisk
  dsimp only
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

/-- A sharp condition with the quantifier order `∃ measurement, ∀ marks`.
The criterion includes zero copies and a one-element witness space. -/
theorem hidden_singleton_minimax_iff (k : ℕ) (ε : ℝ) :
    (∃ M : POVM Bool (Fin k → W × Bool),
      1 - M.prob (copies k (fun _ => false)) true ≤ ε ∧
        ∀ z, M.prob (copies k (marked z)) true ≤ ε) ↔
      hiddenRisk (Fintype.card W) k ≤ ε := by
  rw [← centroidRisk_singletonMean (W := W)]
  apply ensemble_minimax_iff _ (copies_unit _ _) (uniformMass W)
    (fun _ => by unfold uniformMass; positivity) uniformMass_sum (fun z => copies k (marked z))
  · intro z
    exact (inner_reject_marked k z).trans (inner_reject_singletonMean k).symm
  · intro z
    exact (inner_singletonMean_marked k z).trans (inner_singletonMean_self k).symm

end QGCT.Quantum
