module

public import QGCT.Gap.Dyadic

/-!
# Linear-size pools with exponential exact batch period

At arity 2k+2, only multiples of 2^k attain the optimal rate. In fact
an integral certificate at that rate needs a gate budget divisible by
2^k, independently of the operational implementation. This concerns
exact equality, not approximate attainment.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k N c b : ℕ} {F : Family n} {D : Pair n}

theorem batch_repeat (T : Pool n) (m N : ℕ) :
    batchCost T (m*N) ≤ m * batchCost T N := by
  apply batchCost_le
  rw [produces_iff]
  simpa only [smul_smul] using (produces_iff.mp (batchCost_spec T N)).smul m

theorem Ladder.repeat_lower (h : Ladder k F D) (N : ℕ) :
    N * ladderCost k (2^k) ≤ 2^k * batchCost (outputs F) N := by
  rw [← ladderCost_scale,← h.batch,mul_comm N]
  exact batch_repeat _ _ _

theorem Ladder.price (h : Ladder k F D) :
    (2 : ℝ)^k * maximumPrice (outputs F) = ladderCost k (2^k) := by
  refine le_antisymm ?_ ?_
  · have hb := ((bounded_overhead (outputs F)).choose_spec (2^k)).1
    rw [h.batch] at hb
    push_cast at hb
    exact hb
  obtain ⟨N,hn,he⟩ := exact_batch F
  have hl : (N : ℝ) * ladderCost k (2^k) ≤ (2 : ℝ)^k * batchCost (outputs F) N :=
    by exact_mod_cast h.repeat_lower N
  rw [he,mul_left_comm] at hl
  exact le_of_mul_le_mul_left hl (Nat.cast_pos.mpr hn)

theorem Ladder.denominator (h : Ladder k F D)
    (he : (N : ℝ) * maximumPrice (outputs F) = c) : 2^k ∣ N := by
  have hu : (N : ℝ) * ladderCost k (2^k) = (2 : ℝ)^k * c := by
    rw [← h.price,← he,mul_left_comm]
  have ht : N * ladderCost k (2^k) = 2^k * c := by exact_mod_cast hu
  exact (ladderCost_coprime k).dvd_of_dvd_mul_right ⟨c,ht⟩

theorem Ladder.budget_dvd (h : Ladder k F D) (p : SubmodPrice n b) (hb : 0 < b)
    (hp : (p.value (outputs F) : ℝ) / b = maximumPrice (outputs F)) : 2^k ∣ b := by
  apply h.denominator (c := p.value (outputs F))
  rw [← hp,mul_div_cancel₀ _ (Nat.cast_pos.mpr hb : (0 : ℝ) < _).ne']

theorem Ladder.period (h : Ladder k F D) (N : ℕ) :
    (batchCost (outputs F) N : ℝ) = N * maximumPrice (outputs F) ↔ 2^k ∣ N := by
  refine ⟨fun he => h.denominator he.symm,?_⟩
  rintro ⟨m,rfl⟩
  rw [Nat.mul_comm (2^k),h.batch,ladderCost_scale,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc,h.price]

theorem Ladder.strict (h : Ladder k F D) (hn : 0 < N) (hs : N < 2^k) :
    (N : ℝ) * maximumPrice (outputs F) < batchCost (outputs F) N := by
  refine lt_of_le_of_ne (((bounded_overhead (outputs F)).choose_spec N).1) ?_
  exact fun he => hs.not_ge (Nat.le_of_dvd hn ((h.period N).mp he.symm))

theorem exponential_period (k : ℕ) :
    ∃ F : Family (2*k+2), F.card = 3*k ∧ poolCost (outputs F) = 4*k + (k+1)/2 ∧
      (∀ N, batchCost (outputs F) N = ladderCost k N) ∧
      (2 : ℝ)^k * maximumPrice (outputs F) = ladderCost k (2^k) ∧
      (∀ N : ℕ, (batchCost (outputs F) N : ℝ) = N * maximumPrice (outputs F) ↔ 2^k ∣ N) ∧
      ∀ (b : ℕ) (p : SubmodPrice (2*k+2) b), 0 < b →
        (p.value (outputs F) : ℝ) / b = maximumPrice (outputs F) → 2^k ∣ b := by
  obtain ⟨F,_,_,_,h,_,_,_⟩ := ladder_exists k (2*k+2) le_rfl
  exact ⟨F,h.card,h.cost,h.batch,h.price,h.period,fun _ p => h.budget_dvd p⟩

end QGCT.Gap.Cover
