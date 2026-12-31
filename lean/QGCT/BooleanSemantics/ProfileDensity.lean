module

public import QGCT.BooleanSemantics.MaskedProfiles
import Mathlib.Tactic.Ring

/-!
# Many hard functions with the same slice profiles

Through a single extra input we count distinct truth tables arising from
shared De Morgan programs. The exceptional base tables number at most
`2^(3 * 2^(n-2))` among the `2^(2^n)` possible tables. Every other base
table remains hard for every number of added parity bits.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n d : ℕ}

/-- An explicit small fraction bound at a budget of `2^n / (4*n)` gates. -/
theorem card_small_dags_fraction (hn : 8 ≤ n) :
    (Boolean.computableFunctions (n + 1) (2 ^ n / (4 * n))).ncard ≤
      2 ^ (3 * 2 ^ (n - 2)) := by
  have hp : 16 * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      omega
  let s := 2 ^ n / (4 * n)
  have hs : s * (4 * n) ≤ 2 ^ n := Nat.div_mul_le_self _ _
  have h₁ := (Nat.mul_le_mul_left s (show 4 ≤ 4 * n by omega)).trans hs
  have h₂ := Nat.mul_le_mul_right s (show 2 * (2 * n + 3) ≤ 5 * n by omega)
  rw [show s * (4 * n) = 4 * (n * s) by ring] at hs
  rw [mul_assoc 2, mul_assoc 5] at h₂
  have h₃ : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2 + (n - 2) = n by omega]
  exact (card_small_dags (n := n) (s := s) (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The excluded set is independent of the number of masks. -/
def hardBases (n : ℕ) : Set (BooleanFunction n) :=
  (Boolean.computableFunctions n (2 ^ n / (4 * n)))ᶜ

theorem hardBases_card (hn : 8 ≤ n) :
    2 ^ (2 ^ n) - 2 ^ (3 * 2 ^ (n - 2)) ≤ (hardBases n).ncard := by
  let F (f : BooleanFunction n) : BooleanFunction (n + 1) := f ∘ Fin.tail
  have hinj : Function.Injective F := by
    intro f g h
    funext x
    simpa only [F, Function.comp_apply, Fin.tail_cons] using congrFun h (Fin.cons false x)
  have hsub : F '' Boolean.computableFunctions n (2 ^ n / (4 * n)) ⊆
      Boolean.computableFunctions (n + 1) (2 ^ n / (4 * n)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨c, hc, hs⟩ := Boolean.mem_computableFunctions.mp hf
    refine Boolean.mem_computableFunctions.mpr ⟨c.mapInputs Fin.succ, ?_, hs⟩
    intro x
    rw [Circuit.eval_mapInputs]
    exact hc (Fin.tail x)
  have hs := (Set.ncard_mono hsub).trans (card_small_dags_fraction hn)
  rw [Set.ncard_image_of_injective _ hinj] at hs
  have hcard : Nat.card (BooleanFunction n) = 2 ^ (2 ^ n) := by
    simp [Nat.card_eq_fintype_card, BooleanFunction, BitString]
  rw [hardBases, Set.ncard_compl, hcard]
  exact Nat.sub_le_sub_left hs _

theorem hardBases_mask_lower {f : BooleanFunction n} (hf : f ∈ hardBases n) (r : ℕ) :
    2 ^ n / (4 * n) ≤ complexity interpretation (single (maskParity f r)) := by
  have h : 2 ^ n / (4 * n) < complexity interpretation (single f) := by
    by_contra! he
    obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
    exact hf (Boolean.mem_computableFunctions.mpr ⟨c, hc, hs.trans_le he⟩)
  have h' := complexity_le_maskParity_add_one f r
  omega

/-- At each order `d`, all counted hard functions are balanced and share
every `d`-coordinate slice profile with one fixed parity of cost at most
`4*d`. The lower bound counts distinct functions, not presentations. -/
theorem many_indistinguishable_masks (hn : 8 ≤ n) (d : ℕ) :
    ∃ g : BooleanFunction (n + (d + 1)), IsBalancedTable g ∧
      complexity interpretation (single g) ≤ 4 * d ∧
      2 ^ (2 ^ n) - 2 ^ (3 * 2 ^ (n - 2)) ≤
        {h : BooleanFunction (n + (d + 1)) | IsBalancedTable h ∧
          (∀ S, S.card ≤ d → SameSlices S g h) ∧
          2 ^ n / (4 * n) ≤ complexity interpretation (single h)}.ncard := by
  refine ⟨maskParity (fun _ : BitString n => false) (d + 1), maskParity_balanced _ _,
    easy_mask_complexity n d, ?_⟩
  have hc := hardBases_card hn
  rw [← Set.ncard_image_of_injective _ (maskParity_injective (n := n) (d + 1))] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨maskParity_balanced _ _, fun _ hs => maskParity_sameSlices _ _ (Nat.lt_succ_of_le hs),
    hardBases_mask_lower hf _⟩

end QGCT.BooleanSemantics
