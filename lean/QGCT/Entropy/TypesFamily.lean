module

public import QGCT.Entropy.TypesMass

/-!
# Simultaneous type-class approximation

The target family may have heterogeneous finite alphabets. In particular
one can index the family by every subtuple of the original readings.
One common uniform source gives balanced approximations to every entropy.
A strict homogeneous inequality can be amplified past any fixed threshold
in the unnormalized logarithms, even with weights of mixed sign.
-/

@[expose] public section

noncomputable section

namespace QGCT.Entropy.Types

open scoped Classical BigOperators
open Filter Topology Finset

variable {Ω I : Type*} {β : I → Type*}
  [Fintype Ω] [Fintype I] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Strict feasibility is preserved by uniform finite approximation on a
common source, simultaneously over all terms of a signed linear functional. -/
theorem eventually_positive (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (X : (i : I) → Ω → β i) (c : I → ℝ)
    (hp : 0 < ∑ i, c i * entropyWith p (X i)) :
    ∀ᶠ k in atTop, 0 < ∑ i, c i * entropy (fun a : Samples p k => X i a.1) := by
  have ht := tendsto_finsetSum
    (f := fun i k => c i * entropy (fun a : Samples p k => X i a.1)) univ
    (fun i _ => (tendsto_entropy p h hs (X i)).const_mul (c i))
  exact ht.eventually_const_lt hp

variable [DecidableEq Ω] [Nonempty Ω]

/-- Positive weighted entropy yields arbitrarily large signed log-cardinality
on the very same permutation source for each term. -/
theorem eventually_large (X : (i : I) → Ω → β i) (c : I → ℝ)
    (hp : 0 < ∑ i, c i * entropy (X i)) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      M < ∑ i, c i * Real.logb 2 (Fintype.card (Set.range (word k (X i)))) := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hd : Tendsto (fun k : ℕ => (k : ℝ) * Fintype.card Ω) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hΩ
  have ht := tendsto_finsetSum
    (f := fun i k => c i * (Real.logb 2 (Fintype.card (Set.range (word k (X i)))) /
      ((k : ℝ) * Fintype.card Ω))) univ
    (fun i _ => (tendsto_log_card (X i)).const_mul (c i))
  have hu := ((tendsto_const_nhds (x := M)).div_atTop hd).eventually_lt ht hp
  filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with k hk hk'
  apply (div_lt_div_iff_of_pos_right (show (0 : ℝ) < k * (Fintype.card Ω : ℝ) by positivity)).mp
  simpa only [Finset.sum_div, mul_div_assoc] using hk

theorem eventually_large_of_mass (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (X : (i : I) → Ω → β i) (c : I → ℝ)
    (hp : 0 < ∑ i, c i * entropyWith p (X i)) (M : ℝ) :
    ∀ᶠ k in atTop, ∀ᶠ t : ℕ in atTop, M < ∑ i, c i * Real.logb 2
      (Fintype.card (Set.range (word t (fun a : Samples p k => X i a.1)))) := by
  filter_upwards [eventually_positive p h hs X c hp] with k hk
  exact eventually_large (fun i (a : Samples p k) => X i a.1) c hk M

/-- One size fits a specified finite collection of heterogeneous readings.
The two parameters control the source probabilities and the word counts. -/
theorem eventually_approximate (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (X : (i : I) → Ω → β i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ t : ℕ in atTop, ∀ i,
      |Real.logb 2 (Fintype.card (Set.range (word t (fun a : Samples p k => X i a.1)))) /
        ((t : ℝ) * Fintype.card (Samples p k)) - entropyWith p (X i)| < ε := by
  have hu : ∀ᶠ k in atTop, ∀ i,
      dist (entropy (fun a : Samples p k => X i a.1)) (entropyWith p (X i)) < ε/2 :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (tendsto_entropy p h hs (X i)) _
      (half_pos he)
  filter_upwards [hu] with k hk
  apply eventually_all.mpr
  intro i
  let Y := fun a : Samples p k => X i a.1
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_log_card Y) _ (half_pos he)] with t ht
  rw [← Real.dist_eq]
  apply (dist_triangle _ (entropy Y) _).trans_lt
  exact (add_lt_add ht (hk i)).trans_eq (add_halves _)

/-- A single alphabet, simultaneous approximation, and exact equal-fiber
identities. Neither the alphabet nor the scale depends on the reading. -/
theorem exists_balanced_approximation (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (X : (i : I) → Ω → β i) {ε : ℝ} (he : 0 < ε) :
    ∃ k t : ℕ, 0 < t ∧ ∀ i,
      let Y := word t (fun a : Samples p k => X i a.1)
      |Real.logb 2 (Fintype.card (Set.range Y)) / ((t : ℝ) * Fintype.card (Samples p k)) -
        entropyWith p (X i)| < ε ∧
      ∀ σ, Fintype.card (Set.range Y) * Fintype.card {ρ // Y ρ = Y σ} =
        Fintype.card (Source (Samples p k) t) := by
  obtain ⟨k, hk⟩ := (eventually_approximate p h hs X he).exists
  obtain ⟨t, ht, hu⟩ := (hk.and (eventually_gt_atTop (0 : ℕ))).exists
  exact ⟨k, t, hu, fun i => ⟨ht i, balanced t _⟩⟩

end QGCT.Entropy.Types
