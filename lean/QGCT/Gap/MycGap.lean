module

public import QGCT.Gap.MycChromatic

/-!
# The finite optimum can exceed the rounded limiting bound by arbitrarily much

On the t-th Mycielski stage the first saving occurs at t+2
copies, but the square of the fractional chromatic number grows
by at most three per step. This leaves an unbounded additive gap
at the last batch size before any saving.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Myc

variable {V I : Type} {G : V → V → Prop} {a b N : ℕ}

attribute [local instance] Stage.finite

theorem stage_saving (t N : ℕ) :
    invariantCost 2 {(stage t).M.target} N < 3*N ↔ t+2 ≤ N := by
  have : Nonempty (stage t).V := (stage t).edge_exists.nonempty
  rw [← threshold t,← (stage t).M.exact_cost]
  exact Iff.rfl

theorem stage_single (t : ℕ) :
    invariantCost 2 {(stage t).M.target} (t+1) = 3*(t+1) := by
  apply le_antisymm
  · have hh := (starting_run 2 {(stage t).M.target}).smul (t+1)
    rw [(stage t).period.ordinary] at hh
    rw [mul_comm 3]
    exact cost_le hh
  exact le_of_not_gt (fun h => by have := (stage_saving t _).mp h; omega)

theorem next_bound (hab : b ≤ a) {k : ℕ} (ht : a*a ≤ k*(b*b)) :
    (a*a+b*b)*(a*a+b*b) ≤ (k+3)*((a*b)*(a*b)) := by
  have h₁ := Nat.mul_le_mul_right (a*a) ht
  have h₂ := Nat.mul_le_mul_right (b*b) (Nat.mul_self_le_mul_self hab)
  nlinarith only [h₁,h₂]

theorem square (t : ℕ) :
    (stage t).a*(stage t).a ≤ (3*t+4)*((stage t).b*(stage t).b) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 3*(t+1)+4 = 3*t+4+3 by omega]
    exact next_bound (stage t).R.order ih

theorem threshold_ratio (r : ℕ) (t : ℕ) (ht : t = 4*r*r) :
    r*(stage t).a ≤ (t+1)*(stage t).b := by
  have ha : r*r*(3*t+4) ≤ (t+1)*(t+1) := by
    rw [ht]
    nlinarith [Nat.zero_le (r*r*r*r)]
  apply Nat.mul_self_le_mul_self_iff.mp
  have h₁ := Nat.mul_le_mul_left (r*r) (square t)
  have h₂ := Nat.mul_le_mul_right ((stage t).b*(stage t).b) ha
  nlinarith only [h₁,h₂]

theorem rounding (r : ℕ) (t : ℕ) (ht : t = 4*r*r) :
    ⌈((t+1:ℕ):ℝ)*invariantRate 2 {(stage t).M.target}⌉₊ + r ≤
      invariantCost 2 {(stage t).M.target} (t+1) := by
  let s := stage t
  have hh : r*s.a ≤ (t+1)*s.b := threshold_ratio r t ht
  have ha := s.R.positive.trans_le s.R.order
  have hr : r ≤ t+1 := by rw [ht]; nlinarith
  rw [stage_single]
  apply (Nat.le_sub_iff_add_le (show r ≤ 3*(t+1) by omega)).mp
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub (by omega),(stage t).period.rate]
  have he : (r:ℝ) ≤ ((t+1:ℕ):ℝ)*((s.b:ℝ)/s.a) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hh
  change ((t+1:ℕ):ℝ)*(3-(s.b:ℝ)/s.a) ≤ _
  push_cast at he ⊢
  linarith only [he]

theorem unbounded_gap (r : ℕ) :
    ∃ (n N a b : ℕ) (f : BooleanFunction n), Period f a b ∧
      (∀ j, invariantCost 2 {f} j < 3*j ↔ N < j) ∧
      ⌈(N:ℝ)*invariantRate 2 {f}⌉₊ + r ≤ invariantCost 2 {f} N := by
  let t := 4*r*r
  exact ⟨_,t+1,_,_,_,(stage t).period,fun _ => stage_saving t _,rounding r t rfl⟩

end Myc

end QGCT.Gap.Slices.Colors
