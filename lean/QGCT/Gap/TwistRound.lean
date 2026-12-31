module

public import QGCT.Gap.TwistShortage

/-!
# Rounding a nonnegative vector with three-term constraints

Each coordinate keeps its mean. Each constraint has a
shortfall bounded on average, even for arbitrarily large
integer demands.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.RandomRound

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type} [Fintype α] [DecidableEq α]

structure Vector (α : Type) where
  w : α → ℝ
  pos : ∀ i, 0 ≤ w i

namespace Vector

variable (v : Vector α)

def trial : Trial α where
  p i := v.w i - (⌊v.w i⌋₊ : ℝ)
  pos i := sub_nonneg.mpr (Nat.floor_le (v.pos _))
  le i := by linarith [Nat.lt_floor_add_one (v.w i)]

def amount (x : α → Bool) (i : α) := ⌊v.w i⌋₊ + Trial.coin x i

theorem average (s : Finset α) :
    v.trial.mean (fun x => ((∑ i ∈ s, v.amount x i : ℕ) : ℝ)) = ∑ i ∈ s, v.w i := by
  simp only [Nat.cast_sum,amount,Nat.cast_add,Trial.interchange,Trial.add,Trial.const,
    Trial.average_coin]
  exact sum_congr rfl fun i _ => by simp [trial]

omit [Fintype α] [DecidableEq α] in
theorem residual {s : Finset α} (hs : s.card = 3) {N : ℕ} (hn : (N:ℝ) ≤ ∑ i ∈ s, v.w i) :
    let j := N - ∑ i ∈ s, ⌊v.w i⌋₊
    j < 3 ∧ (j:ℝ) ≤ ∑ i ∈ s, v.trial.p i := by
  let j := N - ∑ i ∈ s, ⌊v.w i⌋₊
  have he : (j:ℝ) ≤ ∑ i ∈ s, v.trial.p i := by
    by_cases h : (∑ i ∈ s, ⌊v.w i⌋₊) ≤ N
    · simp only [trial,j,Nat.cast_sub h,Nat.cast_sum,sum_sub_distrib]
      linarith
    rw [show j = 0 from Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    exact sum_nonneg fun i _ => v.trial.pos i
  refine ⟨?_,he⟩
  have hu : (j:ℝ) < 3 := by
    refine lt_of_le_of_lt he ?_
    have hl : (∑ i ∈ s, v.trial.p i) < ∑ _i ∈ s, (1:ℝ) := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      intro i _
      simp only [trial]
      linarith [Nat.lt_floor_add_one (v.w i)]
    simpa [hs] using hl
  exact_mod_cast hu

theorem short {s : Finset α} (hs : s.card = 3) {N : ℕ} (hn : (N:ℝ) ≤ ∑ i ∈ s, v.w i) :
    v.trial.mean (fun x => ((N-∑ i ∈ s, v.amount x i : ℕ) : ℝ)) ≤ 8/27 := by
  obtain ⟨hj,he⟩ := v.residual hs hn
  simp only [amount,sum_add_distrib,← Nat.sub_sub]
  exact v.trial.expected hs _ hj he

end Vector

end QGCT.Gap.Cover.RandomRound
