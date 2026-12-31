module

public import QGCT.Agreement.Walsh

/-!
# A fourth moment estimate using the three pairings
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

variable [DecidableEq I] {e : I → BitString n}

omit [Fintype I] in
theorem PairCode.collision (he : PairCode e) (x y a b : I)
    (hh : shift (e x) (e y) = shift (e a) (e b)) :
    (x = y ∧ a = b) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases h : x = y
  · refine Or.inl ⟨h,he.inj ?_⟩
    subst y
    funext j
    have hu := congrFun hh j
    simp only [shift] at hu
    exact (show ∀ r s t : Bool, (r ^^ r) = (t ^^ s) → s = t from by decide) _ _ _ hu
  exact Or.inr (he.distinct _ _ _ _ h hh)

omit [Fintype I] in
theorem contribution (he : PairCode e) (v : I → ℝ) (x y a b : I) :
    (if shift (e x) (e y) = shift (e a) (e b)
      then (v x * v y) * (v a * v b) else 0) ≤
    (if x=y then if a=b then v x ^ 2 * v a ^ 2 else 0 else 0) +
    (if x=a then if y=b then v x ^ 2 * v y ^ 2 else 0 else 0) +
    (if x=b then if y=a then v x ^ 2 * v y ^ 2 else 0 else 0) := by
  split
  · rename_i h
    rcases he.collision x y a b h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [ite_true,← sq]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    · simp only [ite_true]
      conv_lhs => rw [← sq,mul_pow]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    · simp only [ite_true]
      rw [show v x * v y * (v y * v x) = v x ^ 2 * v y ^ 2 by ring]
      exact le_add_of_nonneg_left (by positivity)
  positivity

theorem fourth (he : PairCode e) (v : I → ℝ) :
    ∑ w, reading e v w ^ 4 ≤ (Fintype.card (BitString n):ℝ) * (3 * energy v ^ 2) := by
  rw [fourth_total]
  apply mul_le_mul_of_nonneg_left _ (mass_pos n).le
  apply le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ =>
    sum_le_sum (fun a _ => sum_le_sum (fun b _ => contribution he v x y a b)))))
  simp only [sum_add_distrib,← ite_sum_zero]
  simp [energy,pow_two,Finset.sum_mul_sum]
  ring_nf
  exact le_rfl
end QGCT.Agreement
