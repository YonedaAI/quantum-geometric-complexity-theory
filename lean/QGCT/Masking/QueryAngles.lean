module

public import QGCT.Masking.QueryAngle

/-!
# An eight-branch distribution that cancels two angular frequencies

Each frequency first gets a two-point distribution with zero mean
cosine. Add the two sampled indices with an independent uniform sign
and take the absolute value. The averaged cosine at any frequency is
the product of the two initial averages.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

open Real

variable {l : ℕ} {p q θ : ℝ}

theorem obtuse_core (hθ : θ ≤ π) (hl : 1/16 < l*θ) :
    ∃ r : ℕ, r ≤ 32*l ∧ cos (r*θ) ≤ 0 := by
  have ht : 0 < θ := pos_of_mul_pos_right (by linarith : (0:ℝ) < l*θ) (Nat.cast_nonneg _)
  let r := ⌈(π/2)/θ⌉₊
  have hx : π/2 ≤ r*θ := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hy : (r:ℝ)*θ < π/2 + θ := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : (0:ℝ) ≤ (π/2)/θ)) ht
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at hh
    exact hh
  refine ⟨r,Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr ?_),
    cos_nonpos_of_pi_div_two_le_of_le hx (by linarith)⟩
  push_cast
  linarith only [hl,pi_le_four]

theorem obtuse (hl : 1/16 < l*θ) (hr : 1/16 < l*(2*π-θ)) :
    ∃ r : ℕ, r ≤ 32*l ∧ cos (r*θ) ≤ 0 := by
  rcases le_total θ π with h|h
  · exact obtuse_core h hl
  obtain ⟨r,h₁,h₂⟩ := obtuse_core (by linarith : 2*π-θ ≤ π) hr
  rw [mul_sub,cos_nat_mul_two_pi_sub] at h₂
  exact ⟨r,h₁,h₂⟩

def turnIndex (r : ℕ) (i : Bool) := if i then r else 0

theorem cancellation_coin (hl : 1/16 < l*θ) (hr : 1/16 < l*(2*π-θ)) :
    ∃ (r : ℕ) (w : Bool → ℝ), r ≤ 32*l ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i * cos (turnIndex r i * θ) = 0 := by
  obtain ⟨r,h₁,h₂⟩ := obtuse hl hr
  let c := cos (r*θ)
  have hd : 0 < 1-c := by unfold c; linarith
  refine ⟨r,fun i => if i then 1/(1-c) else -c/(1-c),h₁,?_,?_,?_⟩
  · rintro (_|_)
    · exact div_nonneg (neg_nonneg.mpr h₂) hd.le
    exact div_nonneg zero_le_one hd.le
  · simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
    field_simp
    ring
  · simp [turnIndex]
    change (1-c)⁻¹*c + -c/(1-c) = 0
    ring

def blend (r s : ℕ) (b : Bool) : ℕ :=
  if b then r+s else (r-s)+(s-r)

theorem blend_le (r s : ℕ) (b : Bool) : blend r s b ≤ r+s := by
  unfold blend
  split <;> omega

theorem blend_cos (r s : ℕ) (θ : ℝ) :
    ∑ b, cos (blend r s b * θ) = 2*cos (r*θ)*cos (s*θ) := by
  have he : cos (((r-s+(s-r) : ℕ):ℝ)*θ) = cos (r*θ-s*θ) := by
    rcases le_total s r with h|h
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,sub_mul]
    rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_mul,← cos_neg (r*θ-s*θ),neg_sub]
  rw [Fintype.sum_bool,show blend r s false = r-s+(s-r) from rfl,he,
    show blend r s true = r+s from rfl,Nat.cast_add,add_mul,cos_add,cos_sub]
  ring

abbrev Branch := Bool × Bool × Bool

def lengths (r s : ℕ) (i : Branch) : ℕ := blend (turnIndex r i.1) (turnIndex s i.2.1) i.2.2

def coefficients (u v : Bool → ℝ) (i : Branch) : ℝ := u i.1 * v i.2.1 / 2

theorem blend_product (r s : ℕ) (u v : Bool → ℝ) (θ : ℝ) :
    ∑ i, coefficients u v i * cos (lengths r s i * θ) =
      (∑ i, u i * cos (turnIndex r i * θ)) * (∑ j, v j * cos (turnIndex s j * θ)) := by
  simp only [Fintype.sum_prod_type,coefficients,lengths,← mul_sum,blend_cos]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Coherent

end QGCT.Masking
