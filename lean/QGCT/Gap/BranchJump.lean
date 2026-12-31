module

public import QGCT.Gap.BranchSymmetric

/-!
# A quantitative bound from a single transition

With k the lower of the two adjacent Hamming weights, the
quantity 4n−3 + 4(2k+1−n)² is harmonic under restriction of
one input bit. Its square root gives an upper bound on the
mean terminal loss, including the exact boundary value.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {φ : ℕ → Bool}

def error (n k : ℕ) : ℝ := 4*n-3 + 4*(2*k+1-(n:ℝ))^2

def score (n k : ℕ) : ℝ := (6*n-5-Real.sqrt (error n k))/4

theorem error_nonneg (hn : 0 < n) (k : ℕ) : 0 ≤ error n k := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold error
  linarith only [ht,sq_nonneg (2*k+1-(n:ℝ))]

theorem error_average (n k : ℕ) : error (n+1) (k+1) = (error n (k+1)+error n k)/2 := by
  unfold error
  push_cast
  ring

theorem sqrt_average {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ 2*Real.sqrt ((a+b)/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,
    Real.sq_sqrt (show 0 ≤ (a+b)/2 by positivity),
    sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem score_step (hn : 0 < n) (k : ℕ) :
    score (n+1) (k+1) ≤ (score n (k+1) + score n k + 3)/2 := by
  unfold score
  rw [error_average]
  push_cast
  linarith only [sqrt_average (error_nonneg hn (k+1)) (error_nonneg hn k)]

theorem score_boundary (hn : 0 < n) (hk : k = 0 ∨ k+1 = n) :
    score n k = (n:ℝ)-1 := by
  have he : error n k = (2*(n:ℝ)-1)^2 := by
    unfold error
    rcases hk with rfl | rfl <;> push_cast <;> ring
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [score,he,Real.sqrt_sq (by linarith)]
  ring

theorem jump_lower (hk : k < n) (h : Jump φ k) : Lower {symmetric n φ} (score n k) := by
  induction n generalizing k φ with
  | zero => omega
  | succ n ih =>
    by_cases he : k = 0 ∨ k+1 = n+1
    · rw [score_boundary (Nat.succ_pos n) he]
      exact symmetric_support hk h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hl : j+1 < n := by omega
    have hr : j < n := by omega
    have ha : Jump (advance φ) j := h
    exact (symmetric_project hl hr h ha (ih hl h) (ih hr ha)).mono
      (score_step (by omega) j)

theorem jump_price (hk : k < n) (h : Jump φ k) :
    score n k + rate (inversionRules n) ∅ {symmetric n φ} ≤
      maximumPrice {symmetric n φ} := (jump_lower hk h).maximum

theorem jump_ordinary (hk : k < n) (h : Jump φ k) :
    score n k + Nat.clog 2 (decrease (panel {symmetric n φ})+1) ≤
      (complexity interpretation (single (symmetric n φ)) : ℝ) :=
  (jump_lower hk h).ordinary_single

end QGCT.Gap.Slices.Branch
