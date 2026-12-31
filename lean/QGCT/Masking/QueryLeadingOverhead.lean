module

public import QGCT.Masking.QueryLeadingMargins

/-!
# Handling a variable ratio between the two dimensions

The occupancy cost depends on 2^l. Choosing 2^l within a fixed
factor of max(1,p/r) means that O(log n) spare bits suffice for
any fixed accuracy whenever both p and r dominate log n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

variable {K p r s u A H : ℕ}

theorem overhead_power (u : ℕ) :
    ∃ H j, 0 < H ∧ ∀ n l, j ≤ n → l ≤ width n → overhead n u l ≤ 2^(H*width n) := by
  let f := fun x : ℕ =>
    u*((x+2)^2*(64*(x+1)^2)) +
    u*x*(x*(24*x) + 2*(x*(6*(x+1)+4)) + (x*6+2) + 2) +
    u*x*(2*x+2)*x^2
  obtain ⟨H,hH⟩ : PolynomiallyBounded f := by unfold f; fun_prop
  obtain ⟨j,hj⟩ := eventually_atTop.1 hH
  refine ⟨H+1,j,by omega,?_⟩
  intro n l hn hl
  have hw : n ≤ 2^width n := by have := width_le n; omega
  have h₁ : overhead n u l ≤ f (2^width n) := by
    unfold overhead f
    rw [mul_comm 2 l,pow_mul]
    gcongr
  apply (h₁.trans (hj _ (hn.trans hw))).trans
  change (2^width n)^H ≤ 2^((H+1)*width n)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem Interior.payment (h : Interior K p r s)
    (hk : 9*(u*64*(H+1)*A) ≤ K) :
    u*64*(H*width (p+r)+1)*A*2^buffer p r ≤ p := by
  let t := u*64*(H+1)*A
  let w := width (p+r)
  have hw : 0 < w := width_pos _
  have hp : 9*t*w ≤ p := (Nat.mul_le_mul_right _ hk).trans h.first
  have hr : 9*t*w ≤ r := (Nat.mul_le_mul_right _ hk).trans h.last
  have hh : t*w*2^buffer p r ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ h.band.rpos
    linarith only [Nat.mul_le_mul_left (t*w) (buffer_upper p r),
      Nat.mul_le_mul_right r hp,Nat.mul_le_mul_right p hr]
  apply le_trans _ hh
  calc
    _ ≤ u*64*((H+1)*w)*A*2^buffer p r := by
      have hl : H*w+1 ≤ (H+1)*w := by rw [add_mul]; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
    _ = _ := by unfold t; ring

theorem Interior.spare (A u : ℕ) :
    ∀ᶠ K in atTop, ∀ p r s, Interior K p r s →
      ∃ h, buffer p r ≤ h ∧ h ≤ p ∧ h ≤ r ∧
        u*64*(h+1)*A*2^buffer p r ≤ p ∧ overhead (p+r) u (buffer p r) ≤ 2^h := by
  obtain ⟨H,j,hH,h⟩ := overhead_power u
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop j,
    eventually_ge_atTop (9*(u*64*(H+1)*A))] with K hk hj ha
  intro p r s b
  have hl := buffer_le p r
  exact ⟨H*width (p+r),hl.trans (Nat.le_mul_of_pos_left _ hH),
    (Nat.mul_le_mul_right _ hk).trans b.first,(Nat.mul_le_mul_right _ hk).trans b.last,
    b.payment ha,h _ _ ((hj.trans b.kp).trans (Nat.le_add_right ..)) hl⟩

end Coherent.Leading

end QGCT.Masking
