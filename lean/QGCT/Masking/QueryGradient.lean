module

public import QGCT.Masking.QueryDifference

/-!
# Discrete amplitude derivatives on Boolean truth tables

A signed same-address derivative loses one degree. The absolute value
is the change along that cube edge. A path of no more than 2ⁿ such
edges reaches any other table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

variable {n t : ℕ} {p : BooleanFunction n → ℂ} {b : ℝ}

def toggle (x : BitString n) (g : BooleanFunction n) := flipSet g {x}

@[simp] theorem toggle_twice (x : BitString n) (g : BooleanFunction n) : toggle x (toggle x g) = g := by
  funext a
  by_cases h : a = x <;> simp [toggle,flipSet,h]

def derivative (p : BooleanFunction n → ℂ) (x : BitString n) (g : BooleanFunction n) : ℂ :=
  p (Function.update g x true) - p (Function.update g x false)

theorem derivative_abs (p : BooleanFunction n → ℂ) (x : BitString n) (g : BooleanFunction n) :
    |(derivative p x g).re| = |(p (toggle x g)).re - (p g).re| := by
  have he (b : Bool) : Function.update g x b = if g x = b then g else toggle x g := by
    funext a
    by_cases h : a = x
    · subst a
      cases hb : g x <;> cases b <;> simp [hb,toggle,flipSet]
    simp [h,toggle,flipSet,ite_apply]
  rw [derivative,Complex.sub_re,he,he]
  cases hb : g x <;> simp [abs_sub_comm]

theorem Expansion.derivative (h : Expansion (t+1) p) (x : BitString n) :
    Expansion t (Coherent.derivative p x) := by
  induction h with
  | @add u v _ _ ih ih' =>
    convert ih.add ih' using 1
    funext f
    unfold Coherent.derivative
    ring
  | supported u S hs hu =>
    by_cases h : x ∈ S
    · refine .supported _ (S.erase x) (by rw [card_erase_of_mem h]; omega) ?_
      intro f g he
      have h' (b : Bool) : u (Function.update f x b) = u (Function.update g x b) := by
        apply hu
        intro a ha
        by_cases hx : a = x
        · simp [hx]
        simp [Function.update_of_ne hx,he a (mem_erase.mpr ⟨hx,ha⟩)]
      rw [Coherent.derivative,Coherent.derivative,h',h']
    have he : Coherent.derivative u x = (fun _ => 0) := by
      funext f
      apply sub_eq_zero.mpr
      apply hu
      intro a ha
      have hx : a ≠ x := fun e => h (e ▸ ha)
      simp [Function.update_of_ne hx]
    rw [he]
    exact Expansion.const _ _

theorem Expansion.constant (h : Expansion 0 p) (f g : BooleanFunction n) : p f = p g := by
  induction h with
  | add _ _ ih ih' => exact congrArg₂ (· + ·) ih ih'
  | supported u S hs hu =>
    have he : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact hu f g (by simp [he])

theorem derivative_path (hb : ∀ x g, |(derivative p x g).re| ≤ b)
    (g : BooleanFunction n) (S : Finset (BitString n)) :
    |(p (flipSet g S)).re| ≤ |(p g).re| + #S*b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have he : flipSet g (insert x S) = toggle x (flipSet g S) := by
      funext a
      by_cases ha : a = x <;> simp [ha,hx,toggle,flipSet]
    have hu := hb x (flipSet g S)
    rw [derivative_abs,← he] at hu
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [ih,hu,abs_sub_abs_le_abs_sub (p (flipSet g (insert x S))).re
      (p (flipSet g S)).re]

theorem derivative_global (hn : 0 ≤ b) (hb : ∀ x g, |(derivative p x g).re| ≤ b)
    (f g : BooleanFunction n) : |(p f).re| ≤ |(p g).re| + 2^n*b := by
  have he : flipSet g (differenceSet g f) = f := by
    funext x
    simp only [flipSet,differenceSet,mem_filter,mem_univ,true_and]
    cases f x <;> cases g x <;> decide
  have hh := derivative_path hb g (differenceSet g f)
  rw [he] at hh
  apply hh.trans
  have hl : #(differenceSet g f) ≤ 2^n := by simpa [BitString] using card_le_univ (differenceSet g f)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hn) _

end Coherent

end QGCT.Masking
