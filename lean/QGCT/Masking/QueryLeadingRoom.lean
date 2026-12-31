module

public import QGCT.Masking.QueryLeadingBand

/-!
# Allocating a small fraction of the spare address bits

A polynomial budget for the fixed circuit overhead can be paid
out of 2^h for any positive fixed fraction h/p. We choose the
fraction after the accuracy and the dimension ratio are fixed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

variable {D p r s A u l : ℕ}

theorem room (hD : 0 < D) (R : ℕ → ℕ) (h : PolynomiallyBounded R) :
    ∀ᶠ p in atTop, R p < 2^(p/D) := by
  obtain ⟨j,hj⟩ := h
  filter_upwards [hj,Noise.block_growth D j] with p hp h₁
  refine (lt_of_le_of_lt hp h₁).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.div_le_div_right (Nat.sub_le p 1)).trans
    (Nat.div_le_div_left Nat.lt_two_pow_self.le hD)

theorem Band.fraction (b : Band D p r s) {M : ℕ} (hM : D ≤ M) (hm : 0 < M) :
    p/M ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [mul_comm r]
  exact (Nat.div_mul_le_self ..).trans (b.left.trans (Nat.mul_le_mul_right _ hM))

theorem spare (D A u l : ℕ) : ∀ᶠ p in atTop, ∀ r s : ℕ, Band D p r s →
    ∃ h : ℕ, l ≤ h ∧ h ≤ p ∧ h ≤ r ∧
      u*64*(h+1)*A*2^l ≤ p ∧ overhead (p+r) u l ≤ 2^h := by
  let M := D+2*(u*64*A*2^l)+1
  have hm : 0 < M := by unfold M; omega
  have hM : D ≤ M := by unfold M; omega
  have ho := room hm (fun p => overhead (p+D*p) u l) (by unfold overhead; fun_prop)
  filter_upwards [ho,eventually_ge_atTop ((l+1)*M)] with p hh hp
  intro r s b
  have hl : l+1 ≤ p/M := (Nat.le_div_iff_mul_le hm).mpr hp
  refine ⟨p/M,by omega,Nat.div_le_self ..,b.fraction hM hm,?_,?_⟩
  · apply le_trans _ (Nat.div_mul_le_self p M)
    calc
      _ ≤ u*64*(2*(p/M))*A*2^l := by gcongr; omega
      _ = p/M*(2*(u*64*A*2^l)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by unfold M; omega)
  apply le_trans _ hh.le
  have hr := b.right
  unfold overhead
  gcongr

theorem band_room (hD : 0 < D) (u : ℕ) :
    ∀ᶠ p in atTop, ∀ r s : ℕ, Band D p r s →
      p+r+1 ≤ s ∧ u*24*(p+r) ≤ s ∧ 2*(p+15) ≤ 2^r := by
  have hu := room hD (fun p => 2*(p+15) + (p+D*p+1) + u*24*(p+D*p)) (by fun_prop)
  filter_upwards [hu] with p hp
  intro r s b
  have hr := b.fraction (le_refl _) hD
  have hl := b.right
  have hv := hp.trans_le ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self p D)).trans b.lower)
  have ht := hp.trans_le (Nat.pow_le_pow_right (by decide) hr)
  refine ⟨by omega,?_,by omega⟩
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left hl p)).trans (by omega)

theorem Band.free (b : Band D p r s) (hr : 2*(p+15) ≤ 2^r) :
    (p+15)*s < 2^(p+r) := by
  rw [pow_add]
  have hh := b.upper
  rw [pow_succ] at hh
  linarith only [Nat.mul_lt_mul_of_pos_left hh (by omega : 0 < p+15),
    Nat.mul_le_mul_left (2^p) hr]

end Coherent.Leading

end QGCT.Masking
