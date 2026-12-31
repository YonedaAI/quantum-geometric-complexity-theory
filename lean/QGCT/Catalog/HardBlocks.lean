module

public import QGCT.Catalog.EasyBlocks
import Mathlib.Tactic.Linarith

/-!
# Two large complexity ranges with a single dividing budget

At m = k+n, the prefix construction admits 2^((2^k−1)2^n)
different functions. Once n is large relative to k, the same budget
misses at least half of the functions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

variable {n : ℕ}

theorem threshold_ge (hk : 0 < k) (n : ℕ) : k+n ≤ threshold k n := by
  have hb : 1 ≤ 2^k-1 := by have := Nat.lt_two_pow_self (n := k); omega
  have h := Nat.mul_le_mul_right (budget n+2*k+3) hb
  rw [Nat.one_mul] at h
  have := arity n
  unfold threshold
  omega

theorem allowance_lt (hk : 0 < k) (hn : k+7 ≤ n) :
    allowance (k+n) (threshold k n) < (2^k-1)*(n+(5*k+18))*budget n := by
  have hb : 1 ≤ 2^k-1 := by have := Nat.lt_two_pow_self (n := k); omega
  have hs := arity n
  have ht : k+n+7 ≤ 2*budget n := by omega
  have hu := Nat.mul_le_mul_left ((2^k-1)*(2*k+3)) ht
  have hv := Nat.mul_le_mul_right (budget n) hb
  have hw : (k+n+7)+(k+n) < 5*budget n := by omega
  unfold allowance threshold
  nlinarith only [hu,hv,hw]

theorem eventually_less (hk : 0 < k) :
    ∃ M : ℕ, ∀ n ≥ M, allowance (k+n) (threshold k n) < 2^(k+n) := by
  have hb : 0 < 2^k-1 := by have := Nat.lt_two_pow_self (n := k); omega
  obtain ⟨M,hM⟩ := shifted_budget (2^k-1) (5*k+18) hb
  refine ⟨max M (k+7),fun n hn => ?_⟩
  have hu := hM n (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hu
  rw [Nat.pow_add]
  exact (allowance_lt hk (by omega)).trans_le hu

abbrev Easy (m r : ℕ) := {f : BooleanFunction m // complexity interpretation (single f) ≤ r}
abbrev Hard (m r : ℕ) := {f : BooleanFunction m // ¬ complexity interpretation (single f) ≤ r}

theorem many_hard (hm : m ≤ r) (hu : allowance m r < 2^m) :
    2^(2^m-1) ≤ Fintype.card (Hard m r) := by
  have hr : r ≤ 2^m := by
    rw [allowance,Nat.add_mul] at hu
    omega
  have hc := (small_outputs hm hr).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show allowance m r ≤ 2^m-1 by omega))
  unfold Hard
  rw [Fintype.card_subtype_compl,show Fintype.card (BooleanFunction m) = 2^(2^m) by
    simp [BooleanFunction,BitString]]
  have he : 2^(2^m) = 2^(2^m-1) * 2 := by
    rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

theorem bands (hk : 0 < k) :
    ∃ M : ℕ, ∀ n ≥ M,
      2^(2^(k+n)-1) ≤ Fintype.card (Hard (k+n) (threshold k n)) ∧
      2^((2^k-1)*2^n) ≤ Fintype.card (Easy (k+n) (threshold k n)) := by
  obtain ⟨M,hM⟩ := eventually_less hk
  exact ⟨M,fun n hn => ⟨many_hard (threshold_ge hk n) (hM n hn),many_easy k n⟩⟩

end Sparse

end QGCT.Catalog
