module

public import QGCT.Restrictions.Power

/-!
# Repeated observations of a common random restriction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

abbrev Sample (n r k : ℕ) := Tape n r × (Fin k → BitString r)

def fits (a : Sample n r k) (f : BooleanFunction n) (g : BooleanFunction r) :=
  ∀ j, agrees f g a.1 (a.2 j)

def readings (r k : ℕ) : Law (Fin k → BitString r) :=
  Law.independent fun _ => cube r

theorem joint_prob {α β : Type*} [Fintype α] [Fintype β] (μ : Law α)
    (ν : Law β) (P : α × β → Prop) :
    (joint μ ν).prob P = μ.mean (fun a => ν.prob fun b => P (a,b)) := by
  rw [Law.prob,joint_mean]
  rfl

namespace Schedule

variable {L : ℕ} (S : Schedule r L)

def tests (n k : ℕ) : Law (Sample n r k) := joint (S.law n) (readings r k)

theorem once (f : BooleanFunction n) (g : BooleanFunction r) (k : ℕ) :
    (S.tests n k).prob (fun a => fits a f g) =
      (S.law n).mean (fun a => chance f g a ^ k) := by
  rw [tests,joint_prob]
  exact mean_congr _ fun a => all_copies (cube r) (agrees f g a) k

theorem twice (f h : BooleanFunction n) (g u : BooleanFunction r) (k : ℕ) :
    (S.tests n k).prob (fun a => fits a f g ∧ fits a h u) =
      (S.law n).mean (fun a => pair f h g u a ^ k) := by
  rw [tests,joint_prob]
  apply mean_congr
  intro a
  refine Eq.trans ?_ (all_copies (cube r) (fun z => agrees f g a z ∧ agrees h u a z) k)
  apply Law.pr_congr
  intro z
  exact forall_and.symm

theorem parity_bound (hn : S.Fast n) (g : BooleanFunction r) (k : ℕ) :
    (S.tests n k).prob (fun a => fits a (Cslib.parity n) g) ≤
      (3/4:ℝ)^k + 8/L := by
  rw [once]
  unfold chance
  have hh := (S.law n).mono fun a =>
    one_power (Law.pr_nonneg _ _) (unit_prob _ _) (chance_corr (Cslib.parity n) g a) k
  rw [Law.add,Law.const,Law.scale] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (S.parity_variance hn g) (by norm_num : (0:ℝ)≤4)).trans ?_
  exact le_of_eq (by ring)

theorem pair_bound (f h : BooleanFunction n) {g u : BooleanFunction r}
    (hg : balanced g) (hu : balanced u) (hgu : balanced (plus g u)) (k : ℕ) :
    (S.tests n k).prob (fun a => fits a f g ∧ fits a h u) ≤
      Real.exp 3 / 4^k + k^2 * (9/(L:ℝ)) := by
  rw [twice]
  unfold pair
  have hh := (S.law n).mono fun a =>
    two_power (Law.pr_nonneg _ _) (unit_prob _ _) (pair_corr f h g u a) k
  rw [Law.add,Law.const,Law.scale,Law.add,Law.add] at hh
  have hs := add_le_add (add_le_add (S.variance f hg) (S.variance h hu))
    (S.variance (plus f h) hgu)
  have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg (k:ℝ))
  exact hh.trans (add_le_add le_rfl (h₁.trans (le_of_eq (by ring))))

end Schedule

end QGCT.Restrictions
