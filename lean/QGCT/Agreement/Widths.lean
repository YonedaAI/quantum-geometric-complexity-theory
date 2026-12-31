module

public import QGCT.Agreement.Invariant

/-!
# Choosing table and projection dimensions uniformly at polynomial budgets
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

open Filter

variable {s A B : ℕ}

def lengthScale (A n : ℕ) := A*(Nat.log 2 n+2)

theorem short (A : ℕ) : ∀ᶠ n in atTop, 1000*(lengthScale A n)^2 ≤ n := by
  let P (j : ℕ) := 1000*(A*(j+2))^2
  obtain ⟨a,ha⟩ : PolynomiallyBounded P := by unfold P; fun_prop
  have he : ∀ᶠ j in atTop, P j ≤ 2^j := by
    filter_upwards [ha,Noise.block_growth 3 a] with j hj hu
    apply (hj.trans hu.le).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨t,ht⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (2^t)] with n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  exact (ht _ (Nat.le_log_of_pow_le (by decide) hn)).trans (Nat.pow_log_le_self 2 hp.ne')

theorem window_power (n A : ℕ) : n^A ≤ 2^lengthScale A n := by
  have h : n ≤ 2^(Nat.log 2 n+2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans (Nat.pow_le_pow_right (by decide)
      (by omega))
  unfold lengthScale
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h _

theorem width_choice (hs : 256 ≤ s) :
    ∃ k : ℕ, Nat.log 2 s ≤ k ∧ k ≤ 2 * Nat.log 2 s ∧ s ≤ 2^k ∧
      4*2^k ≤ s * Nat.log 2 s ∧ s * Nat.log 2 s < 8*2^k := by
  let t := s * Nat.log 2 s
  have hh : 8 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) hs
  have hp : 8*s ≤ t := (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hh)
  have ht : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  have h₁ : 4*2^k ≤ t := by
    rw [show 4 = 2^2 by decide,← pow_add,← hk]
    exact Nat.pow_log_le_self 2 (by omega)
  have h₂ : t < 8*2^k := by
    have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
    rw [hk,Nat.succ_eq_add_one,show 2+k+1=3+k by omega,pow_add] at he
    exact he
  have h₃ : k ≤ 2 * Nat.log 2 s := by
    have h' : t ≤ s*s := Nat.mul_le_mul_left _ (Nat.log_le_self ..)
    have hu : 2^(2+k) ≤ (2:ℕ)^(2*(Nat.log 2 s+1)) := by
      rw [pow_add,mul_comm 2 (Nat.log 2 s + 1),pow_mul, sq (2^(Nat.log 2 s+1))]
      exact h₁.trans (h'.trans (Nat.mul_le_mul
        (Nat.lt_pow_succ_log_self (by decide) s).le (Nat.lt_pow_succ_log_self (by decide) s).le))
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
    omega
  have h₄ : s ≤ 2^k := by omega
  exact ⟨k,(Nat.log_mono_right h₄).trans_eq (Nat.log_pow (by decide : 1 < 2) _),h₃,h₄,h₁,h₂⟩

theorem height (hn : 16 ≤ n) :
    8 * lengthScale A n ≤ 32*A * Sparse.width n := by
  have hh : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  unfold lengthScale Sparse.width
  rw [mul_assoc,mul_comm 32,mul_assoc,← mul_assoc 8, mul_comm 8, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)
end QGCT.Agreement
