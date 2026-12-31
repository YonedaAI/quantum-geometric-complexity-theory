module

public import QGCT.Masking.QueryFingerprintTest

/-!
# One-sided quantum certification with half the truth table in queries

For every exceptional class of tables with density δ, a single
experiment uses at most half the input length in bit queries, always
rejects the class and has average acceptance at least 1−2δ over all
tables. The workspace may grow with the number of characters.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Fingerprint

variable {n t : ℕ}

theorem half_masks (n : ℕ) : Fintype.card (BooleanFunction n) ≤ 2 * #(masks n (2^n/2)) := by
  let all := (univ : Finset (BitString n)).powerset
  let big := all.filter (fun S => ¬ #S ≤ 2^n/2)
  have he : #(masks n (2^n/2)) + #big = Fintype.card (BooleanFunction n) := by
    rw [masks,show big = all.filter (fun S => ¬ #S ≤ 2^n/2) from rfl]
    dsimp only [all]
    rw [card_filter_add_card_filter_not]
    simp [BooleanFunction]
  have hi : #big ≤ #(masks n (2^n/2)) := by
    apply card_le_card_of_injOn (fun S => Sᶜ)
    · intro S hS
      have hh : ¬ #S ≤ 2^n/2 := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by
        rw [card_compl,rows]
        exact (show ∀ a b : ℕ, ¬ a ≤ b/2 → b-a ≤ b/2 by omega) _ _ hh⟩
    intro S _ U _ h
    exact compl_injective h
  omega

theorem all_masks (t : ℕ) (F : Finset (BooleanFunction n)) :
    ∃ A : Experiment n t, (∀ f ∈ F, A.accept f = 0) ∧
      (#(masks n t):ℝ) * (∑ f, (1 - A.accept f)) ≤ #F * (Fintype.card (BooleanFunction n):ℝ) := by
  have : Nonempty (masks n t) := ⟨∅,by simp [masks]⟩
  have hh := exclude (J := masks n t) Subtype.val Subtype.val_injective
    (t := t) (fun j => (mem_filter.mp j.property).2) F
  simpa only [Fintype.card_coe] using hh

theorem half (F : Finset (BooleanFunction n)) :
    ∃ A : Experiment n (2^n/2), (∀ f ∈ F, A.accept f = 0) ∧
      (∑ f, (1 - A.accept f)) ≤ 2 * (#F:ℝ) := by
  obtain ⟨A,hA,hh⟩ := all_masks (2^n/2) F
  refine ⟨A,hA,?_⟩
  have hd : (Fintype.card (BooleanFunction n):ℝ) ≤ 2 * (#(masks n (2^n/2)):ℝ) := by
    exact_mod_cast half_masks n
  have hp : 0 < (#(masks n (2^n/2)):ℝ) := by
    linarith only [hd,show (0:ℝ)<Fintype.card (BooleanFunction n) by positivity]
  apply le_of_mul_le_mul_left _ hp
  exact hh.trans ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg #F)).trans_eq (by ring))

end Coherent.Fingerprint

end QGCT.Masking
