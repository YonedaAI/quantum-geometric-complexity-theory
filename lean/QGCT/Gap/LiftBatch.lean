module

public import QGCT.Gap.LiftGates

/-!
# Simultaneous transfer at every finite batch size

First compute the switched input coordinates and substitute them
into an optimal batch for the original function. Then expose the
result as the first input of a weighted majority with one tie vote.
Each step preserves the chosen number of copies.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {k r n : ℕ}

def attach (f : BooleanFunction n) (x : BitString n) : BitString (n+1) := Fin.cons (f x) x

theorem lower_project (n : ℕ) :
    coordinates (lowerBits (n := n)) ⊆ inputs (n+1) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,rfl⟩

theorem attach_cost (f : BooleanFunction n) (N : ℕ) :
    batchCost (coordinates (attach f)) N ≤ batchCost {f} N := by
  apply batch_relative
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero => exact Or.inr rfl
  | succ i => exact Or.inl ⟨i,funext fun x => by simp [attach]⟩

@[simp] theorem lower_attach (f : BooleanFunction n) (x : BitString n) :
    lowerBits (attach f x) = x := funext fun i => by simp [lowerBits,attach]

theorem encode_batch (hr : k+4 ≤ 2^r) (g : BooleanFunction k) (N : ℕ) :
    batchCost {embed r g} N ≤ batchCost {g} N + N*(5*k+18*halfway r+10) := by
  let p := k+(r+3)
  let d : BooleanFunction (p+1) := fun z => z 0
  let φ : BitString (p+1) → Room k r := lowerBits
  let q : BooleanFunction p := g ∘ feed
  have hs : poolCost {finish φ d} ≤ 18*halfway r + 10 :=
    cost_from_inputs (finish_cost hr (lower_project p) ⟨0,rfl⟩)
  have he : finish φ d ∘ attach q = embed r g := by
    funext z
    change finish φ d (attach q z) = _
    have h₀ : d (attach q z) = g (feed (φ (attach q z))) := by
      rw [show φ (attach q z) = z from lower_attach _ _]
      rfl
    rw [finish_correct φ g _ h₀,show φ (attach q z) = z from lower_attach _ _]
  have hu := (batch_singleton (attach q) (finish φ d) N).trans
    (Nat.add_le_add (attach_cost _ _) ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ hs)))
  have hq : batchCost {q} N ≤ N*(5*k) + batchCost {g} N :=
    (batch_singleton feed g N).trans
      (Nat.add_le_add_right ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ (feed_cost k r))) _)
  rw [he] at hu
  rw [Nat.mul_add N _ 10,Nat.mul_add N (5*k)]
  rw [Nat.mul_add N] at hu
  omega

def bits (k : ℕ) := Nat.clog 2 (k+4)

theorem bits_enough (k : ℕ) : k+4 ≤ 2^bits k := Nat.le_pow_clog (by decide) _

theorem half_bound (k : ℕ) : halfway (bits k) ≤ 2*k+5 := by
  have hp : 0 < bits k := Nat.clog_pos (by decide) (by omega)
  have hl : 2^(bits k).pred < k+4 := Nat.pow_pred_clog_lt_self _ (by omega)
  have he : 2^bits k = 2^(bits k).pred * 2 := by rw [← pow_succ,show (bits k).pred + 1 = bits k from Nat.succ_pred_eq_of_pos hp]
  unfold halfway
  omega

theorem encode_linear (g : BooleanFunction k) (N : ℕ) :
    batchCost {embed (bits k) g} N ≤ batchCost {g} N + N*(41*k+100) := by
  apply (encode_batch (bits_enough k) g N).trans
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_left _ (by have := half_bound k; omega)


end QGCT.Gap.Slices.Lift
