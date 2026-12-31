module

public import QGCT.Agreement.Fibres

/-!
# A sharp-order obstruction even after averaging every translation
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

variable {s r j B : ℕ} {f : BooleanFunction n} {z : Fin m → BitString n}

theorem order_lower (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (hd : #(support z) * #(support z) < 2^d) (hs : affordable n s r d k)
    (hm : 0 < m) (hB : 0 < B)
    (ho : 2^d * B^(2*j) ≤ 2^(n+1))
    (hh : ∀ g, Small s g → 2 * response j f z g < (m:ℝ)^(2*j)) :
    (B:ℝ)^2 * (2:ℝ)^k < 3*((2:ℝ)^k-1+#(support z)) := by
  obtain ⟨R,hR⟩ := compress_rows z hd
  let x (i : Index z) := Interpolation.project R i
  have hx : Function.Injective x := hR
  have hv : 0 < mass (signs z f) := by rw [signs_mass]; positivity
  rw [← distinct_card]
  apply list_bound hx ((feature_code d).comp hx) _ hv (Nat.cast_pos.mpr hB)
  intro W w a
  have ha := hh _ ((predict_comp R hn hr W w a).trans (hs a))
  have hu := invariant_margin R (predict W w a) f z (B := (B:ℝ)) (by exact_mod_cast ho) ha
  rw [eq_output] at hu
  rw [signs_mass]
  exact hu

theorem moment_necessary (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (hd : (B^2 * 2^k)^2 ≤ 2^d) (hs : affordable n s r d k)
    (hm : 0 < m) (hB : 2 ≤ B) (ho : 2^d * B^(2*j) ≤ 2^(n+1))
    (hh : ∀ g, Small s g → 2 * response j f z g < (m:ℝ)^(2*j)) :
    B^2 * 2^k < 12 * #(support z) := by
  by_cases ht : #(support z) < B^2 * 2^k
  · have hp : #(support z) * #(support z) < 2^d := by
      rw [← sq]
      exact (Nat.pow_lt_pow_left ht (by decide : (2:ℕ) ≠ 0)).trans_le hd
    apply factor hB
    rw [mul_comm]
    exact order_lower hn hr hp hs hm (by omega) ho hh
  have hp : 0 < B^2 * 2^k := by positivity
  omega

def reduced (n : ℕ) := (n+2)/2

theorem half_margin (n d : ℕ)
    (hd : d + 2 * Nat.clog 2 (n+2) ≤ 2 * halfOrder n) :
    2^d * reduced n ^ (2 * halfOrder n) ≤ 2^(n+1) := by
  have hj := (resolves n).pos
  obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hp : (n+2)^(2*j) < 2^(n+1) :=
    lt_of_not_ge (fun h => (show j < halfOrder n by omega).not_ge ((order_iff n j).mpr h))
  have ht : 2^d * (n+2)^2 ≤ 2^(2*halfOrder n) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_pow_clog (by decide : 1 < 2) (n+2)) 2)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*halfOrder n) by positivity)
  calc
    _ = 2^d * (2 * reduced n)^(2*halfOrder n) := by rw [mul_pow]; ring
    _ ≤ 2^d * (n+2)^(2*halfOrder n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold reduced; omega) _)
    _ = 2^d * (n+2)^2 * (n+2)^(2*j) := by
      rw [hj',Nat.mul_succ,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul ht hp.le
end QGCT.Agreement
