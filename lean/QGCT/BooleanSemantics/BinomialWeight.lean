module

public import QGCT.BooleanSemantics.ArcMoments
import Mathlib.Tactic.Ring

/-!
# Average binomial weight across a balanced cut

A discrete quadratic lower estimate for binomial coefficients combined with
the two moment estimates gives a constant fraction of the central binomial
coefficient on average. All inequalities here are over the natural numbers.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Finset

variable {m k : ℕ} {D : Finset (Fin (m * m))}

private theorem choose_step (hk : k < m / 2) :
    2 * m * m.choose (k + 1) ≤
      2 * m * m.choose k + 4 * (m - 2 * k - 1) * m.choose (m / 2) := by
  let d := m - 2 * k - 1
  let C := m.choose (m / 2)
  have hd : k + 1 + d = m - k := by unfold d; omega
  have he : m.choose (k + 1) * (m - k) =
      m.choose k * (m - k) + m.choose (k + 1) * d := by
    rw [← Nat.choose_succ_right_eq, ← Nat.mul_add, hd]
  have hb : 2 * m * m.choose (k + 1) ≤ (m - k) * 4 * C :=
    Nat.mul_le_mul (by omega) (Nat.choose_le_middle _ _)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m - k)
  calc
    (m - k) * (2 * m * m.choose (k + 1)) = 2 * m * (m.choose (k + 1) * (m - k)) := by ring
    _ = (m - k) * (2 * m * m.choose k) + 2 * m * m.choose (k + 1) * d := by rw [he]; ring
    _ ≤ (m - k) * (2 * m * m.choose k) + (m - k) * 4 * C * d :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
    _ = (m - k) * (2 * m * m.choose k + 4 * d * C) := by ring

private theorem lower_half_choose (hk : k ≤ m / 2) :
    2 * m * m.choose (m / 2) ≤
      2 * m * m.choose k + (m - 2 * k) ^ 2 * m.choose (m / 2) := by
  induction hk using Nat.decreasingInduction with
  | self => exact Nat.le_add_right _ _
  | of_succ k hk ih =>
    have hd : 4 * (m - 2 * k - 1) + (m - 2 * (k + 1)) ^ 2 = (m - 2 * k) ^ 2 := by
      rw [show m - 2 * k - 1 = (m - 2 * (k + 1)) + 1 by omega,
        show m - 2 * k = (m - 2 * (k + 1)) + 2 by omega]
      ring
    apply ih.trans
    refine (Nat.add_le_add_right (choose_step hk) _).trans ?_
    rw [add_assoc, ← add_mul, hd]

/-- Equivalently, `choose m k` is at least the middle coefficient times
`1 - (m - 2*k)^2 / (2*m)` for positive `m`. -/
theorem quadratic_choose_lower (hk : k ≤ m) :
    2 * m * m.choose (m / 2) + 4 * m * k * m.choose (m / 2) ≤
    2 * m * m.choose k + (4 * k ^ 2 + m ^ 2) * m.choose (m / 2) := by
  obtain ⟨d, hd, h⟩ : ∃ d : ℕ, d ^ 2 + 4 * m * k = 4 * k ^ 2 + m ^ 2 ∧
      2 * m * m.choose (m / 2) ≤ 2 * m * m.choose k + d ^ 2 * m.choose (m / 2) := by
    by_cases h : k ≤ m / 2
    · refine ⟨m - 2 * k, ?_, lower_half_choose h⟩
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ m by omega)
      rw [ha, Nat.add_sub_cancel_left]
      ring
    · refine ⟨m - 2 * (m - k), ?_, ?_⟩
      · rw [show m - 2 * (m - k) = 2 * k - m by omega]
        have he : 2 * k - m + m = 2 * k := Nat.sub_add_cancel (by omega)
        calc
          (2 * k - m) ^ 2 + 4 * m * k =
            (2 * k - m + m) ^ 2 + m ^ 2 := by
              rw [show 4 * m * k = 2 * m * (2 * k - m + m) by rw [he]; ring]
              ring
          _ = 4 * k ^ 2 + m ^ 2 := by rw [he]; ring
      · simpa only [Nat.choose_symm hk] using
          lower_half_choose (show m - k ≤ m / 2 by omega)
  refine (Nat.add_le_add_right h _).trans ?_
  rw [add_assoc, ← add_mul, hd]

/-- The precise first moment for a balanced split. -/
theorem Balanced.twice_sum_tails (h : Balanced D) (hm : 2 ≤ m) :
    2 * (∑ σ ∈ cyclesOn univ, (tails D σ).card) = m * (m - 1).factorial := by
  rw [sum_tails_card hm, ← mul_assoc, h, mul_assoc]
  have he : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
    simpa only [show m - 2 + 1 = m - 1 by omega] using (Nat.factorial_succ (m - 2)).symm
  rw [he]

private theorem weighted_bound_aux {s k : ℕ} (hm : 6 ≤ m) (hk : 2 * k = m * (m - 1))
    (hs : m * s + 2 * k ^ 2 * (m - 3).factorial ≤
      m * k * ((m - 2).factorial + (k + 1) * (m - 3).factorial)) :
    8 * s ≤ (2 * m ^ 2 + 3 * m) * (m - 1).factorial := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let u := a + 6
  let L := (a + 3).factorial
  change 2 * k = u * (a + 5) at hk
  change u * s + 2 * k ^ 2 * L ≤ u * k * ((a + 4).factorial + (k + 1) * L) at hs
  rw [Nat.factorial_succ (a + 3)] at hs
  apply Nat.le_of_mul_le_mul_left _ (by unfold u; omega : 0 < u)
  apply Nat.le_of_add_le_add_right (b := 16 * k ^ 2 * L)
  calc
    u * (8 * s) + 16 * k ^ 2 * L = 8 * (u * s + 2 * k ^ 2 * L) := by ring
    _ ≤ 8 * (u * k * ((a + 4) * L + (k + 1) * L)) := Nat.mul_le_mul_left _ hs
    _ = 2 * u * (2 * k) * (2 * (a + 4) * L + (2 * k + 2) * L) := by ring
    _ ≤ 2 * u * (2 * k) * (2 * (a + 4) * L + (2 * k + 2) * L) +
        u * u * (a + 5) * a * L := Nat.le_add_right _ _
    _ = u * ((2 * u ^ 2 + 3 * u) * (a + 5).factorial) + 16 * k ^ 2 * L := by
      rw [show 16 * k ^ 2 * L = 4 * (2 * k) ^ 2 * L by ring, hk,
        Nat.factorial_succ (a + 4), Nat.factorial_succ (a + 3)]
      unfold L u
      ring

/-- For `m ≥ 6` the variance is at most `3*m/8`, written without division. -/
theorem Balanced.eight_sum_tails_sq_le (h : Balanced D) (hm : 6 ≤ m) :
    8 * (∑ σ ∈ cyclesOn univ, (tails D σ).card ^ 2) ≤
      (2 * m ^ 2 + 3 * m) * (m - 1).factorial :=
  weighted_bound_aux hm h (sum_tails_sq_bound (by omega) D)

private theorem average_aux {N C s t W : ℕ} (hm : 0 < m)
    (hs : 2 * s = m * N) (ht : 8 * t ≤ (2 * m ^ 2 + 3 * m) * N)
    (hw : N * (2 * m * C) + 4 * m * s * C ≤
      2 * m * W + (4 * t + N * m ^ 2) * C) :
    N * C ≤ 4 * W := by
  apply Nat.le_of_mul_le_mul_left _ hm
  apply Nat.le_of_add_le_add_right (b := (4 * m ^ 2 + 3 * m) * N * C)
  calc
    m * (N * C) + (4 * m ^ 2 + 3 * m) * N * C =
      2 * (N * (2 * m * C) + 2 * m * (m * N) * C) := by ring
    _ = 2 * (N * (2 * m * C) + 4 * m * s * C) := by rw [← hs]; ring
    _ ≤ 2 * (2 * m * W + (4 * t + N * m ^ 2) * C) := Nat.mul_le_mul_left _ hw
    _ = 4 * m * W + (8 * t + 2 * N * m ^ 2) * C := by ring
    _ ≤ 4 * m * W + ((2 * m ^ 2 + 3 * m) * N + 2 * N * m ^ 2) * C :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht _)) _
    _ = m * (4 * W) + (4 * m ^ 2 + 3 * m) * N * C := by ring

/-- The average binomial weight is at least one quarter of the middle
coefficient. No concentration or asymptotic assumption is required. -/
theorem Balanced.binomial_weight (h : Balanced D) (hm : 6 ≤ m) :
    (m - 1).factorial * m.choose (m / 2) ≤
      4 * ∑ σ ∈ cyclesOn univ, m.choose (tails D σ).card := by
  apply average_aux (by omega : 0 < m) (h.twice_sum_tails (by omega)) (h.eight_sum_tails_sq_le hm)
  have hk (σ : Perm (Fin m)) : (tails D σ).card ≤ m := by
    simpa using (tails D σ).card_le_univ
  have hs := sum_le_sum (s := cyclesOn univ) (fun σ _ => quadratic_choose_lower (hk σ))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, smul_eq_mul, card_cyclesOn,
    card_univ, Fintype.card_fin] at hs
  simpa only [mul_assoc] using hs

end QGCT.BooleanSemantics
