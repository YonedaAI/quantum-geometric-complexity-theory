module

public import QGCT.Masking.QueryInterpolationReduction
public import QGCT.Masking.QueryInterpolationParity
public import QGCT.Masking.NoiseOrderLower

/-!
# Uniform interpolation bound for arbitrary prescribed labels

Every partial truth table on at most 2^k addresses extends to a
shared De Morgan circuit of size at most 45n + C·2^k/(k+2), with one
absolute constant C. The cost of reducing the original input width
is paid only once.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter
open scoped Classical

namespace Coherent.Interpolation

variable {n k : ℕ}

theorem overhead : ∃ B : ℕ, ∀ j : ℕ,
    80*(j+2)^4 + (j+2)*(2*j+1)*6*8 ≤ B * 2^((j-1)/8) := by
  let P (j : ℕ) := 80*(j+2)^4 + (j+2)*(2*j+1)*6*8
  obtain ⟨d,hd⟩ : PolynomiallyBounded P := by unfold P; fun_prop
  have he : ∀ᶠ j in atTop, P j ≤ 2^((j-1)/8) := by
    filter_upwards [hd,Noise.block_growth 3 d] with j h₁ h₂
    exact h₁.trans h₂.le
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  refine ⟨max 1 ((range m).sup P),fun j => ?_⟩
  rcases le_or_gt m j with h|h
  · exact (hm j h).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (le_sup (f := P) (mem_range.mpr h)).trans
    ((le_max_right ..).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem overhead_projection (hn : 16 ≤ n) (W : Fin (2*k+1) → BitString n) :
    (k+2) * poolCost (coordinates (project W)) ≤
      (k+2)*(45*n) + ((k+2)*(2*k+1)*6*8) * 2^(2*Sparse.width n) := by
  by_cases h : 2*k+1 ≤ 5*Sparse.width n
  · apply le_add_right
    exact Nat.mul_le_mul_left _ ((packed W hn h).trans_eq (by ring))
  apply (Nat.mul_le_mul_left _ (project_linear W)).trans
  apply le_add_left
  have he : n+1 ≤ 8 * 2^(2*Sparse.width n) := by
    have hh : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) n
    apply hh.trans
    rw [show 8 = 2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold Sparse.width; omega)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))).trans_eq (by ring)

theorem total : ∃ C : ℕ, ∀ n ≥ 16, ∀ k : ℕ, ∀ S : Finset (BitString n),
    #S ≤ 2^k → ∀ f : BooleanFunction n, ∃ g : BooleanFunction n,
      Fits S f g ∧ (k+2)*size g ≤ (k+2)*(45*n) + C*2^k := by
  obtain ⟨A,hA⟩ := dense
  obtain ⟨B,hB⟩ := overhead
  refine ⟨48*A+2*B,?_⟩
  intro n hn k S hS f
  have hh : #S*#S < 2^(2*k+1) := by
    apply (Nat.mul_le_mul hS hS).trans_lt
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨W,hW⟩ := projected S hh
  obtain ⟨u,hu⟩ := compressed hW f
  obtain ⟨v,hv,hc⟩ := interpolate (A := A) hA (card_image_le.trans hS :
    #(S.image (project W)) ≤ _) u
  refine ⟨v ∘ project W,fun x hx => (hv _ (mem_image_of_mem _ hx)).trans (hu _ hx),?_⟩
  apply (Nat.mul_le_mul_left _ (project_size _ _)).trans
  rw [mul_add]
  have h₁ : (k+2) * poolCost (coordinates (project W)) ≤ (k+2)*(45*n)+B*2^k := by
    by_cases h : 2*k+1 ≤ 5*Sparse.width n
    · apply le_add_right
      exact Nat.mul_le_mul_left _ ((packed W hn h).trans_eq (by ring))
    apply (overhead_projection hn W).trans
    apply Nat.add_le_add_left
    apply (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (hB k))).trans
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : (k+2)^3*(40*(2*k+1+1)) ≤ B*2^k := by
    apply le_trans _ ((Nat.le_add_right _ _).trans (hB k) |>.trans
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (by omega : (k-1)/8 ≤ k))))
    nlinarith only [Nat.zero_le ((k+2)^3)]
  unfold allowance at hc
  linarith only [h₁,h₂,hc]

end Coherent.Interpolation

end QGCT.Masking
