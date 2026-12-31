module

public import QGCT.Catalog.PrefixWires

/-!
# Unrestricted circuit complexity from single additional rotated inputs

For each prefix, give a copy of the requested function with that
prefix rotated one step. The sum of these relative complexities, plus
4m²+9m+1 ordinary gates, bounds the original shared gate complexity.
The copies are used one at a time, in separate relative problems.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

def rotated (f : BooleanFunction m) (j : Fin m) := rename j.cycleRange.symm f

def charge (f : BooleanFunction m) (j : Fin m) := (price (rotated f j)).value {f}

def bill (f : BooleanFunction m) (j : ℕ) :=
  poolCost (insert (f ∘ pack j) (stages m m))

theorem one_rotation (f : BooleanFunction m) (j : Fin m) :
    bill f j.val ≤ bill f (j.val+1) + charge f j + 4 := by
  let Y := insert (f ∘ pack (j.val+1)) (stages m m)
  let Z := insert (f ∘ unwind j) Y
  have hw : ∀ i, (fun x => unwind j x i) ∈ Y := by
    intro i
    right
    exact stages_mono m (show j.val + 1 ≤ m by omega)
      (coord_stage (j.val+1) (j.cycleRange i))
  have hg : rotated f j ∘ unwind j ∈ Y := Or.inl (unwind_wire f j)
  have hc : poolCost Z ≤ bill f (j.val+1) + charge f j :=
    substitute f (unwind j) Y hw hg
  have hs : Synthesis interpretation Z {f ∘ pack j.val} 4 := by
    have he : f ∘ pack j.val = fun x => if x j then
        (f ∘ unwind j) x else (f ∘ pack (j.val+1)) x := funext (unwind_value f j)
    rw [he]
    exact branch (show (fun x => x j) ∈ Z from Or.inr (Or.inr (input_stage _ _)))
      (.of_mem (Or.inl rfl)) (.of_mem (Or.inr (Or.inl rfl)))
  have h := Voting.synthesis_cost hs
  rw [Set.singleton_union] at h
  have hz : stages m m ⊆ Z := fun _ hu => Or.inr (Or.inr hu)
  exact ((optimalPrice m).mono (Set.insert_subset_insert hz)).trans
    (h.trans (Nat.add_le_add_right hc _))

theorem telescope (u : ℕ → ℕ) (v : Fin m → ℕ)
    (h : ∀ i : Fin m, u i.val ≤ u (i.val + 1) + v i) :
    u 0 ≤ u m + ∑ i, v i := by
  have he : (∑ i : Fin m, u i.val) + u m =
      u 0 + ∑ i : Fin m, u (i.val+1) := by
    let F : Fin (m+1) → ℕ := fun i => u i.val
    exact (Fin.sum_univ_castSucc F).symm.trans (Fin.sum_univ_succ F)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at ht
  omega

def overhead (m : ℕ) := m*(4*m) + 9*m + 1

/-- The overhead is quadratic and independent of the function. -/
theorem sum_bound (f : BooleanFunction m) :
    complexity interpretation (single f) ≤ (∑ j, charge f j) + overhead m := by
  have h := telescope (bill f) (fun j => charge f j + 4)
    (fun j => (one_rotation f j).trans (Nat.add_assoc _ _ _).le)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at h
  have hb : bill f m ≤ m*(4*m) + (5*m+1) := seed_cost f
  have hc : complexity interpretation (single f) ≤ bill f 0 := by
    have he : f ∘ pack 0 = f := funext fun x => congrArg f (pack_zero x)
    rw [← optimalPrice_singleton,bill,he]
    exact (optimalPrice m).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  unfold overhead
  omega

theorem charge_le (f : BooleanFunction m) (j : Fin m) :
    charge f j ≤ complexity interpretation (single f) :=
  (price _).circuit_bound _

theorem charge_sum_le (f : BooleanFunction m) :
    (∑ j, charge f j) ≤ m * complexity interpretation (single f) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => charge_le f j)

/-- One prefix already detects the gate complexity up to linear loss
and additive quadratic overhead. -/
theorem one_bound (hm : 0 < m) (f : BooleanFunction m) :
    ∃ j, complexity interpretation (single f) ≤ m * charge f j + overhead m := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (charge f)
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0,hm⟩,Finset.mem_univ _⟩)
  refine ⟨j,(sum_bound f).trans (Nat.add_le_add_right ?_ _)⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i hi => hj i hi)

/-- Uniform formulation including the empty input cube. -/
theorem some_renaming (f : BooleanFunction m) :
    ∃ σ : Equiv.Perm (Fin m), complexity interpretation (single f) ≤
      m * (price (rename σ f)).value {f} + overhead m := by
  cases m with
  | zero =>
    refine ⟨Equiv.refl _,?_⟩
    simpa using sum_bound f
  | succ m =>
    obtain ⟨j,hj⟩ := one_bound (Nat.succ_pos _) f
    exact ⟨j.cycleRange.symm,hj⟩

end Auxiliary

end QGCT.Catalog
