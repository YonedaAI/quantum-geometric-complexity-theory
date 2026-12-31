module

public import QGCT.LinearRank.Exponential

/-!
# Local distance to the Ingleton cone

The ten pools occurring in one inequality form a common test set against
every competitor. Uniform approximation on these pools alone requires
exponential error or an exponential violation by the competitor. The
competitor need not have a gate bound, and can be rescaled arbitrarily.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical
open Cslib Finset
open QGCT.Balance (width budget)

variable {α : Type*}

def testPools (A B C D : Set α) : Finset (Set α) :=
  {A, B, C ∪ D, A ∪ B ∪ C, A ∪ B ∪ D, A ∪ B, A ∪ C, A ∪ D, B ∪ C, B ∪ D}

theorem gap_distance (p q : Rank α) (a : ℝ) (A B C D : Set α) :
    ∃ S ∈ testPools A B C D,
      p.gap A B C D - a * q.gap A B C D ≤ 10 * |p.value S - a * q.value S| := by
  obtain ⟨S, hS, hm⟩ := exists_max_image (testPools A B C D)
    (fun T => |p.value T - a * q.value T|) ⟨A, by simp [testPools]⟩
  have h₁ (T) (hT : T ∈ testPools A B C D) := (le_abs_self _).trans (hm T hT)
  have h₂ (T) (hT : T ∈ testPools A B C D) := (neg_le_abs _).trans (hm T hT)
  refine ⟨S, hS, ?_⟩
  rw [Rank.gap_eq, Rank.gap_eq]
  linarith only [h₁ A (by simp [testPools]), h₁ B (by simp [testPools]),
    h₁ (C ∪ D) (by simp [testPools]), h₁ (A ∪ B ∪ C) (by simp [testPools]),
    h₁ (A ∪ B ∪ D) (by simp [testPools]), h₂ (A ∪ B) (by simp [testPools]),
    h₂ (A ∪ C) (by simp [testPools]), h₂ (A ∪ D) (by simp [testPools]),
    h₂ (B ∪ C) (by simp [testPools]), h₂ (B ∪ D) (by simp [testPools])]

/-- A single set of at most ten pools works for all nearly Ingleton
competitors simultaneously. There is no gate or freeness condition on `q`. -/
theorem near_sqrt_distance {n : ℕ} (hn : 142 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4 * p.value {f} < width n * budget n).card ≤ n + 2^(2^n / 2) ∧
      ∃ (Z : Pool n) (X Y : BooleanFunction n),
        ∀ (q : Rank (BooleanFunction n)) (a τ : ℝ), 0 ≤ a → q.LocalIngleton τ →
        ∃ S ∈ testPools (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z),
          (2 : ℝ)^(n/4) * budget n < a * τ + 10 * |(p.value S : ℝ) - a * q.value S| := by
  obtain ⟨p, hp, Z, X, Y, _, ht⟩ := near_sqrt_exponential hn
  refine ⟨p, hp, Z, X, Y, ?_⟩
  intro q a τ ha hi
  obtain ⟨S, hS, he⟩ := gap_distance p.realRank q a
    (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
  have hu := hi Z X Y
  rw [Rank.andOrGap_eq] at hu
  rw [SubmodPrice.realRank_value] at he
  exact ⟨S, hS, by linarith [mul_le_mul_of_nonneg_left hu ha]⟩

end QGCT.LinearRank
