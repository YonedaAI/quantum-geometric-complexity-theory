module

public import QGCT.Gap.FullChain

/-!
# Savings amplify in arity and in batch size

A one-gate improvement anywhere on an unrestricted simultaneous
parity computation repeats independently along the merger chain
and across groups of copies. The estimate includes both leftover
inputs and leftover pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k m n N M : ℕ}

def copies (k N : ℕ) := batchCost {parity (k+1)} N
def saved (k N : ℕ) := 4*k*N - copies k N

theorem copies_le (k N : ℕ) : copies k N ≤ 4*k*N := by
  apply (batchCost_upper _ _).trans
  rw [Lift.cost_single,parity_exact (n := k+1) (Nat.succ_pos _),Nat.add_sub_cancel,mul_comm N]

theorem saved_eq (k N : ℕ) : copies k N + saved k N = 4*k*N :=
  Nat.add_sub_of_le (copies_le k N)

theorem saved_series (k m N : ℕ) : saved k N + saved m N ≤ saved (k+m) N := by
  have he : copies (k+m) N ≤ copies k N + copies m N := series k m N
  linarith only [he,saved_eq k N,saved_eq m N,saved_eq (k+m) N]

theorem saved_parallel (k N M : ℕ) : saved k N + saved k M ≤ saved k (N+M) := by
  have he : copies k (N+M) ≤ copies k N + copies k M := batchCost_subadd _ _ _
  linarith only [he,saved_eq k N,saved_eq k M,saved_eq k (N+M)]

theorem many (c : ℕ → ℕ) (h : ∀ i j, c i + c j ≤ c (i+j)) (k m : ℕ) :
    (m/k)*c k ≤ c m := by
  have ht (r : ℕ) : r*c k ≤ c (k*r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul,Nat.mul_succ]
      exact (Nat.add_le_add_right ih _).trans (h _ _)
  apply (ht _).trans
  apply le_trans (Nat.le_add_left _ (c (m%k)))
  simpa only [Nat.mod_add_div] using h (m%k) (k*(m/k))

theorem amplify (k N m M : ℕ) :
    (m/k)*(M/N)*saved k N ≤ saved m M := by
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (many _ (saved_parallel k) N M)).trans
    (many (fun i => saved i M) (fun i j => saved_series i j M) k m)

theorem amplify_one (h : copies k N < 4*k*N) (m M : ℕ) :
    copies m M + (m/k)*(M/N) ≤ 4*m*M := by
  have hp : 1 ≤ saved k N := by unfold saved; omega
  have hv := (Nat.mul_le_mul_left _ hp).trans (amplify k N m M)
  rw [Nat.mul_one] at hv
  exact (Nat.add_le_add_left hv _).trans (saved_eq _ _).le

theorem readout_batch {r : ℕ} (hr : 0 < r) {F : BitString n → BitString r}
    (h : parity r ∘ F = parity n) (N : ℕ) :
    batchCost {parity n} N ≤ batchCost (Voting.coordinates F) N + 4*(r-1)*N := by
  rw [← h]
  apply (Voting.batch_singleton F (parity r) N).trans
  apply Nat.add_le_add_left
  apply (batchCost_upper _ _).trans
  rw [Lift.cost_single,parity_exact hr,mul_comm N]

theorem saving_readout {r : ℕ} (hr : 0 < r) {F : BitString (k+1) → BitString r}
    (h : parity r ∘ F = parity (k+1))
    (hb : batchCost (Voting.coordinates F) N < 4*(k+1-r)*N) :
    copies k N < 4*k*N := by
  have ht : r ≤ k+1 := by
    by_contra! ht
    rw [Nat.sub_eq_zero_of_le ht.le,mul_zero,zero_mul] at hb
    omega
  have hh := Nat.add_lt_add_right hb (4*(r-1)*N)
  rw [← add_mul,← mul_add,show k+1-r+(r-1) = k by omega] at hh
  exact (readout_batch hr h N).trans_lt hh

end QGCT.Gap.Slices.Full
