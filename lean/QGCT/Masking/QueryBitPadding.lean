module

public import QGCT.TensorPricing.GraphOptimal
public import QGCT.Moments.Experiment

/-!
# Turning a rank cutoff into one bit of transmission price

A fixed identity block aligns the integral cutoff with a power of two.
The block depends only on the trial dimensions. The original marked
projector is left unchanged. The construction works over every field.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical
open QGCT.Moments QGCT.TensorPricing Matrix

namespace Coherent.Binary

variable {n m t : ℕ}

def base (n m t : ℕ) := n + Nat.clog 2 m * (2*t) + 2

def limit (n m t : ℕ) := ((2*2^n+1)*m^(2*t)+3)/4

def extra (n m t : ℕ) := 2^base n m t + 1 - limit n m t

abbrev Labels (n m t : ℕ) := Trials n m (2*t) ⊕ Fin (extra n m t)

theorem limit_le (n m t : ℕ) : limit n m t ≤ 2^n*m^(2*t) := by
  have h : (2*2^n+1)*m^(2*t) ≤ 4*(2^n*m^(2*t)) := by
    rw [← mul_assoc]
    have : 0 < 2^n := by positivity
    exact Nat.mul_le_mul_right _ (by omega)
  unfold limit
  omega

theorem space (n m t : ℕ) : 4*(2^n*m^(2*t)) ≤ 2^base n m t := by
  rw [base,pow_add _ _ 2,mul_comm _ ((2:ℕ)^2),pow_add,pow_mul 2 (Nat.clog 2 m)]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) m) _))

theorem labels_bound (n m t : ℕ) : Fintype.card (Labels n m t) ≤ 2^(base n m t + 1) := by
  rw [Fintype.card_sum,trials_card,Fintype.card_fin,pow_succ]
  have h := space n m t
  have h₀ : 0 < 2^base n m t := by positivity
  unfold extra
  omega

variable (K : Type*) [Field K] (D : Probe n m) (g : BooleanFunction n)

def padded (t : ℕ) : Matrix (Labels n m t) (Labels n m t) K :=
  diagonal fun i => match i with
    | .inl x => if D.evenFlag g t x then 1 else 0
    | .inr _ => 1

theorem idempotent : padded K D g t * padded K D g t = padded K D g t := by
  rw [padded,diagonal_mul_diagonal]
  congr 1
  funext i
  cases i with
  | inl x => cases h : D.evenFlag g t x <;> simp [h]
  | inr x => simp

theorem padded_rank : (padded K D g t).rank = Phase.count (D.evenFlag g t) + extra n m t := by
  classical
  rw [padded,rank_diagonal,Fintype.card_subtype,card_filter,Fintype.sum_sum_type,
    Phase.count,Quantum.accepting,card_filter]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro x _
    cases h : D.evenFlag g t x <;> simp [h]
  simp

theorem rank_test : (padded K D g t).rank ≤ 2^base n m t ↔ D.Below g t := by
  rw [D.below_rank,D.level_eq,padded_rank]
  change Phase.count _ + extra n m t ≤ _ ↔ Phase.count _ + 1 < limit n m t + 1
  have hu := limit_le n m t
  have hv := space n m t
  unfold extra
  omega

theorem rank_interval : base n m t ≤ Nat.clog 2 (padded K D g t).rank ∧
    Nat.clog 2 (padded K D g t).rank ≤ base n m t + 1 := by
  refine ⟨?_,Nat.clog_le_of_le_pow ((rank_le_card_width _).trans (labels_bound ..))⟩
  have hu := limit_le n m t
  have hv := space n m t
  have h : 2^(base n m t - 1) * 2 = 2^base n m t := by
    rw [← pow_succ,Nat.sub_add_cancel (by unfold base; omega)]
  have hl : base n m t - 1 < Nat.clog 2 (padded K D g t).rank := by
    rw [Nat.lt_clog_iff_pow_lt (by decide),padded_rank]
    unfold extra
    omega
  omega

theorem exact_bits : Nat.clog 2 (padded K D g t).rank =
    if D.Below g t then base n m t else base n m t + 1 := by
  obtain ⟨hl,hu⟩ := rank_interval (t := t) K D g
  have he := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).trans (rank_test (t := t) K D g)
  split
  · exact le_antisymm (he.mpr ‹_›) hl
  have hn := mt he.mp ‹_›
  omega

end Coherent.Binary

end QGCT.Masking
