module

public import QGCT.Masking.QueryEntropyComparison

/-!
# A circuit count retaining the leading coefficient

Charge a factor of s! for the arrangements of a circuit skeleton.
A dyadic estimate gives 2^(ps) ≤ 2^(2s) s! when p is the integer
logarithm of s. This leaves just ps plus O(s) bits including all
input translations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open scoped Classical

namespace Coherent.Leading

open Witness

variable {n p s : ℕ}

theorem factorial_lower (h : 2^p ≤ s) :
    2^(p*s) ≤ 2^(2^(p+1)) * s.factorial := by
  induction p generalizing s with
  | zero =>
    simp only [zero_mul,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ p ih =>
    let m := 2^(p+1)
    have hh := ih (s := m) (Nat.pow_le_pow_right (by decide) (by omega))
    have hp : m ≤ s := h
    have he : (p+1)*s = m + p*m + (p+1)*(s-m) := by
      linarith only [congrArg ((p+1)*·) (Nat.sub_add_cancel hp)]
    calc
      _ = 2^m * 2^(p*m) * m^(s-m) := by rw [he,pow_add,pow_add,pow_mul 2 (p+1)]
      _ ≤ 2^m * (2^m * m.factorial) * m^(s-m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
      _ = 2^(2^(p+1+1)) * (m.factorial*m^(s-m)) := by
        rw [pow_succ 2 (p+1),pow_mul 2 (2^(p+1))]
        change 2^m * (2^m * m.factorial) * m^(s-m) = (2^m)^2 * (m.factorial*m^(s-m))
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.factorial_mul_pow_sub_le_factorial hp)

theorem circuit_count (n s : ℕ) :
    #(Table.circuits n s) * s.factorial ≤ 2^circuitBits n s := by
  have he : {g : BooleanFunction n | Small s g} = Boolean.computableFunctions n s :=
    Set.ext fun _ => small_iff _
  rw [Table.circuits,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,he]
  apply (Boolean.card_computableFunctions_mul_factorial_le n s).trans
  let d := Nat.clog 2 (n+s+1)
  have hd : n+s+1 ≤ 2^d := Nat.le_pow_clog (by decide) _
  change _ ≤ 2^(d+(3+d*2)*s+d)
  rw [pow_add,pow_add,pow_mul _ (3+d*2),pow_add _ 3,pow_mul _ d 2]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hd _)) _)) (by omega)

theorem count (hn : n+1 ≤ s) (hs : 2^p ≤ s) (hu : s < 2^(p+1)) :
    #(cloud (Table.circuits n s)) ≤ 2^((p+14)*s) := by
  have hd : Nat.clog 2 (n+s+1) ≤ p+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ 2 (p+1)]
    omega
  have hl : circuitBits n s + 2^(p+1) ≤ (p+13)*s + p*s := by
    unfold circuitBits
    dsimp only
    have ht : p < 2^p := Nat.lt_two_pow_self
    rw [pow_succ 2 p]
    linarith only [show p+1 ≤ s by omega,hs,hd,Nat.mul_le_mul_right s hd]
  apply (Table.cloud_card _).trans
  have hh : #(Table.circuits n s) ≤ 2^((p+13)*s) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(p*s))
    apply (Nat.mul_le_mul_left _ (factorial_lower hs)).trans
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ (circuit_count n s)).trans
    rw [mul_comm,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hl
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end Coherent.Leading

end QGCT.Masking
