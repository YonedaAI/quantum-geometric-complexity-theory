module

public import QGCT.Masking.QueryEntropyScale

/-!
# Large circuit budgets contain all the required sparse tables

When s ≥ n^6, the polynomial overhead of the systematic projections
is absorbed into half the gate budget. An absolute fraction of the
support scale B/d fits in the other half.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Entropy

open Interpolation (bits bits_scale Dense)

variable {n s r k A : ℕ}

theorem overhead_small (hn : 16 ≤ n) (hk : k ≤ n) :
    2*(k+2)*(64*(n+1)^2) ≤ n^6 := by
  have hu : 1024 ≤ n^3 := (by decide : 1024 ≤ 16^3).trans (Nat.pow_le_pow_left hn _)
  calc
    _ ≤ 2*(2*n)*(64*(2*n)^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = 1024*n^3 := by ring
    _ ≤ n^3*n^3 := Nat.mul_le_mul_right _ hu
    _ = n^6 := by ring

theorem allocation (hn : 16 ≤ n) (hs : n^6 ≤ s) (hk : Scale n s r k)
    (hr : 4096*(r+2)*A ≤ 2^r) : cost n k A ≤ (k+2)*s := by
  have hv : n+1 ≤ s := by
    have hh := (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 6)).trans hs
    nlinarith
  have h₀ : 4096*(n+1-k)*A*2^k ≤ bits n s := by
    apply le_trans _ hk.lower
    have hh := Nat.mul_le_mul_right A (Nat.mul_le_mul_left 4096 hk.short)
    have ht := Nat.mul_le_mul_left (gap n s) hr
    exact Nat.mul_le_mul_right _ (by linarith only [hh,ht])
  have h₁ := (h₀.trans (Nat.le_succ _)).trans (bits_scale hn hv).2
  have h₂ := Nat.mul_le_mul_left (16*s) hk.large
  have h₃ := Nat.mul_le_mul_left (k+2) ((overhead_small hn hk.le).trans hs)
  unfold cost
  linarith only [h₁,h₂,h₃]

theorem power_room (A : ℕ) : ∃ r : ℕ, 4096*(r+2)*A ≤ 2^r := by
  obtain ⟨j,hj⟩ : PolynomiallyBounded (fun r => 4096*(r+2)*A) := by fun_prop
  exact (hj.and (power_domination j)).exists.imp fun _ h => h.1.trans h.2.le

theorem large_faces (hA : Dense A) (hn : 16 ≤ n) (hs : n^6 ≤ s) (hu : bits n s ≤ 2^n)
    (hr : 4096*(r+2)*A ≤ 2^r) (hw : 2^(r+1) ≤ n) {q : ℕ}
    (hq : 4*2^r * gap n s * q ≤ bits n s) :
    Faces (fun f => f ∈ Table.circuits n s) q := by
  obtain ⟨k,hk⟩ := exists_scale hn hs hu hw
  have hv : n+1 ≤ s := by
    have hh := (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 6)).trans hs
    nlinarith
  have hg : 0 < gap n s := (bounds hn hv hu).1
  have hq' : q ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*2^r*gap n s)
    apply hq.trans
    exact hk.upper.trans_eq (by ring)
  intro S hS
  refine ⟨fun _ => false,fun f hf => (Table.in_circuits f).mpr ?_⟩
  let T := S.filter fun x => f x
  have he : table T = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [table,T,hx]
    simp [table,T,hx,hf x hx]
  rw [← he]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
  exact (entropy hA hk.le T ((card_filter_le ..).trans (hS.trans hq'))).trans (allocation hn hs hk hr)

end Coherent.Entropy

end QGCT.Masking
