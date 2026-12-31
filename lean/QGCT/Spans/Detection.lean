module

public import QGCT.Spans.Escape
public import QGCT.Spans.Saturate

/-!
# Three probes identify a row on which cost remains unpaid
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def chance (C : Code n) (R : Finset (BitString n)) :=
  out C R (unit n) + linearChance C R + pairChance C R

theorem linear_pos (C : Code n) (R : Finset (BitString n)) : 0 ≤ linearChance C R :=
  Law.nonneg _ (fun _ => out_pos _ _ _)

theorem pair_pos (C : Code n) (R : Finset (BitString n)) : 0 ≤ pairChance C R :=
  Law.nonneg _ (fun _ => Law.nonneg _ fun _ => out_pos _ _ _)

theorem chance_pos (C : Code n) (R : Finset (BitString n)) : 0 ≤ chance C R :=
  add_nonneg (add_nonneg (out_pos _ _ _) (linear_pos _ _)) (pair_pos _ _)

theorem detect (h : ¬ C.Full R) : 1 ≤ 4 * chance C R := by
  have ht := out_pos C R (unit n)
  have hl := linear_pos C R
  have hp := pair_pos C R
  unfold chance
  by_cases he : C.Fits R (unit n)
  · by_cases hv : ∀ i, C.Fits R (lit i)
    · have hs : ¬ Stable C R := fun hs => h (algebra_full hs he hv)
      unfold Stable at hs
      push Not at hs
      obtain ⟨x,y,hxy⟩ := hs
      have hh := products C R x y
      rw [show out C R (bitAnd x.val y.val) = 1 by simp [out,hxy]] at hh
      linarith
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    have hh := linear_experiment C R i
    rw [show out C R (lit i) = 1 by simp [out,hi]] at hh
    linarith
  rw [show out C R (unit n) = 1 by simp [out,he]]
  linarith

def balance (k : ℕ) (r : Row n) (C : Code n) :=
  (depth C r.points:ℝ)*reward k r + unpaid r C

theorem pay_balance (k : ℕ) (r : Row n) (C : Code n) (g : BooleanFunction n) :
    balance k r C + reward k r * out C r.points g ≤
      balance k r (extend C g) + gain r C g := by
  have hh : (depth C r.points:ℝ) + out C r.points g ≤ depth (extend C g) r.points := by
    unfold out
    split
    · rw [add_zero]; exact_mod_cast depth_mono _ (retain C g)
    rename_i hn
    exact_mod_cast deeper hn
  unfold balance unpaid gain
  linarith only [mul_le_mul_of_nonneg_right hh (reward_pos k r)]

theorem unpaid_chance (r : Row n) (hp : 0 < k) (C : Code n) :
    unpaid r C ≤ (8*k) * (reward k r * chance C r.points) := by
  by_cases hh : C.Full r.points
  · rw [complete_paid r hh]
    exact mul_nonneg (by positivity) (mul_nonneg (reward_pos _ _) (chance_pos _ _))
  refine (unpaid_le r C).trans ?_
  refine (le_mul_of_one_le_right (target_pos r) (detect hh)).trans ?_
  unfold reward
  exact le_of_eq (by field_simp; ring)

end QGCT.Spans
