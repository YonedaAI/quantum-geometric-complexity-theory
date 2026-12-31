module

public import QGCT.Deletion.Votes

/-!
# A logarithmic allowance for polynomially many independent addresses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

def horizon (n d : ℕ) := n + 16 * (2*(n+1)^d+1).size + 21

theorem span_charge {j n d : ℕ} (h : j < 2*(n+1)^d+1) :
    (block j).length + n ≤ horizon n d := by
  let l := 2*(n+1)^d+1
  have hs : j.size ≤ l.size := Nat.size_le.mpr (h.trans (Nat.size_le.mp le_rfl))
  rw [charge]
  unfold horizon
  unfold l at hs
  omega

theorem span_upper (n d : ℕ) :
    horizon n d + 1 ≤ (54+16*d)*(n+1) := by
  have hn : n+1 ≤ 2^(n+1) := Nat.lt_two_pow_self.le
  have hp := Nat.pow_le_pow_left hn d
  rw [←pow_mul] at hp
  have he : (2*(n+1)^d+1).size ≤ (n+1)*d+2 := by
    rw [Nat.size_le,pow_add]
    have hl : 0 < 2^((n+1)*d) := by positivity
    omega
  unfold horizon
  nlinarith only [he,show 0 ≤ n by omega]

theorem absorbs (d n : ℕ) (hn : (54+16*(d+1))^d ≤ n+1) :
    (horizon n (d+1)+1)^d ≤ (n+1)^(d+1) := by
  refine (Nat.pow_le_pow_left (span_upper n (d+1)) d).trans ?_
  rw [mul_pow,pow_succ,mul_comm ((n+1)^d)]
  exact Nat.mul_le_mul_right _ hn
end QGCT.Deletion
