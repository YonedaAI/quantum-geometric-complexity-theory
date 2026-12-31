module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-!
# Images of a block under cyclic permutations

If two finite blocks have the same size but differ, a single spanning cycle can
map one onto the other. Start with a bijection of the two blocks extended to a
permutation. Swapping the successors of two vertices on different orbits merges
the orbits. The orbit of an edge crossing the block boundary always contains both
types of vertex, so the swaps can be chosen to preserve the image of the block.
-/

@[expose] public section

namespace QGCT.BooleanSemantics

open Equiv Equiv.Perm Finset

variable {V : Type*} [DecidableEq V]

/-- Swapping successors between two disjoint orbits joins their base points. -/
theorem sameCycle_mul_swap_of_not_sameCycle [Finite V] {σ : Perm V} {i j : V}
    (hne : ¬ σ.SameCycle i j) : (σ * swap i j).SameCycle i j := by
  let τ := σ * swap i j
  change τ.SameCycle i j
  by_contra h
  have hstep (n : ℕ) : τ.SameCycle i ((σ ^ n) (σ j)) := by
    induction n with
    | zero =>
      have h0 := (SameCycle.refl τ i).apply_right
      simpa [τ] using h0
    | succ n ih =>
      have hi : (σ ^ n) (σ j) ≠ i := by
        intro he
        exact hne (he ▸ ((SameCycle.refl σ j).apply_right.pow_right (n := n))).symm
      have hj : (σ ^ n) (σ j) ≠ j := fun he => h (he ▸ ih)
      rw [pow_succ', Perm.mul_apply]
      have he : τ ((σ ^ n) (σ j)) = σ ((σ ^ n) (σ j)) := by
        simp only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne hi hj]
      rw [← he]
      exact ih.apply_right
  obtain ⟨n, hn⟩ := (SameCycle.refl σ j).apply_left.exists_nat_pow_eq
  exact h (hn ▸ hstep n)

/-- The joined orbit contains the entire original orbit. -/
theorem sameCycle_mul_swap_of_sameCycle [Finite V] {σ : Perm V} {i j : V}
    (hne : ¬ σ.SameCycle i j) {x : V} (hx : σ.SameCycle i x) :
    (σ * swap i j).SameCycle i x := by
  let τ := σ * swap i j
  have hij : τ.SameCycle i j := sameCycle_mul_swap_of_not_sameCycle hne
  obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
  clear hx
  change τ.SameCycle i _
  induction n with
  | zero => simp only [pow_zero, one_apply]; exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    by_cases hi : (σ ^ n) i = i
    · rw [hi]
      simpa [τ] using hij.apply_right
    by_cases hj : (σ ^ n) i = j
    · rw [hj]
      simpa [τ] using (SameCycle.refl τ i).apply_right
    have he : τ ((σ ^ n) i) = σ ((σ ^ n) i) := by
      simp only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne hi hj]
    rw [← he]
    exact ih.apply_right

private theorem image_mul_swap_eq (σ : Perm V) (A : Finset V) {i j : V}
    (hij : i ∈ A ↔ j ∈ A) : A.image (σ * swap i j) = A.image σ := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => ?_) ?_
  · refine mem_image.mpr ⟨swap i j x, ?_, rfl⟩
    by_cases hi : x = i
    · subst x
      simpa using hij.mp hx
    by_cases hj : x = j
    · subst x
      simpa using hij.mpr hx
    rw [swap_apply_of_ne_of_ne hi hj]
    exact hx
  · rw [card_image_of_injective _ σ.injective, card_image_of_injective _ (σ * swap i j).injective]

/-- Every other block of the same cardinality is the image of `A` under
some permutation consisting of a single cycle. -/
theorem exists_cycle_image [Fintype V] (A T : Finset V)
    (hcard : T.card = A.card) (hne : T ≠ A) :
    ∃ σ : Perm V, σ.IsCycleOn Set.univ ∧ A.image σ = T := by
  classical
  obtain ⟨a, haT, haA⟩ := not_subset.mp (show ¬ T ⊆ A from
    fun h => hne (eq_of_subset_of_card_le h hcard.ge))
  let S := univ.filter (fun σ : Perm V => A.image σ = T)
  have hS : S.Nonempty := by
    let e : ↥A ≃ ↥T := Fintype.equivOfCardEq (by simpa using hcard.symm)
    refine ⟨e.extendSubtype, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => e.extendSubtype_mem x hx) ?_
    rw [card_image_of_injective _ e.extendSubtype.injective, hcard]
  let orbit := fun σ : Perm V => univ.filter (σ.SameCycle a)
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image S (fun σ => (orbit σ).card) hS
  have him : A.image σ = T := (mem_filter.mp hσ).2
  have hall (j : V) : σ.SameCycle a j := by
    by_contra hj
    obtain ⟨i, hiA, hi⟩ : ∃ i ∈ A, σ i = a := mem_image.mp (him.symm ▸ haT)
    obtain ⟨b, hb, hbj⟩ : ∃ b, σ.SameCycle a b ∧ (b ∈ A ↔ j ∈ A) := by
      by_cases hjA : j ∈ A
      · refine ⟨i, ?_, iff_of_true hiA hjA⟩
        rw [← sameCycle_apply_right, hi]
      · exact ⟨a, SameCycle.rfl, iff_of_false haA hjA⟩
    have hne' : ¬ σ.SameCycle b j := fun h => hj (hb.trans h)
    let τ := σ * swap b j
    have hτ : τ ∈ S := mem_filter.mpr ⟨mem_univ _, (image_mul_swap_eq σ A hbj).trans him⟩
    have hab : τ.SameCycle a b := (sameCycle_mul_swap_of_sameCycle hne' hb.symm).symm
    have hsub : orbit σ ⊆ orbit τ := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, hab.trans
        (sameCycle_mul_swap_of_sameCycle hne' (hb.symm.trans (mem_filter.mp hx).2))⟩
    have hlt : orbit σ ⊂ orbit τ := by
      refine (ssubset_iff_of_subset hsub).mpr ⟨j, ?_, fun hj' => hj (mem_filter.mp hj').2⟩
      exact mem_filter.mpr ⟨mem_univ _, hab.trans (sameCycle_mul_swap_of_not_sameCycle hne')⟩
    exact (not_le_of_gt (card_lt_card hlt)) (hmax τ hτ)
  exact ⟨σ, ⟨Set.bijOn_univ.mpr σ.bijective,
    fun x _ y _ => (hall x).symm.trans (hall y)⟩, him⟩

end QGCT.BooleanSemantics
