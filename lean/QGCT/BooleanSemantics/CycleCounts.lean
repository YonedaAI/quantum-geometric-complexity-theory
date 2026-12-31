module

public import QGCT.BooleanSemantics.CycleImages
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting cycles by contracting an arc

A cycle on a finite block fixes the vertices outside the block. Deleting an
arc `i → j` by swapping the two successors removes `j` from the block. This is
a bijection between cycles containing the arc and cycles on the smaller block.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Equiv.Perm Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Finset V}
  {σ : Perm V} {i j : V}

open Classical in
/-- Cycles spanning precisely the active block, with every inactive point fixed. -/
def cyclesOn (U : Finset V) : Finset (Perm V) :=
  univ.filter fun σ => σ.IsCycleOn U ∧ ∀ z ∉ U, σ z = z

theorem mem_cyclesOn : σ ∈ cyclesOn U ↔ σ.IsCycleOn U ∧ ∀ z ∉ U, σ z = z := by
  simp [cyclesOn]

@[simp] theorem mem_cyclesOn_univ : σ ∈ cyclesOn univ ↔ σ.IsCycleOn Set.univ := by
  simp [mem_cyclesOn]

omit [Fintype V] in
private theorem bijOn_of_fixes (h : ∀ z ∉ U, σ z = z) : Set.BijOn σ U U := by
  have hin (x : V) (hx : x ∈ U) : σ x ∈ U := by
    by_contra he
    exact he ((σ.injective (h _ he)).symm ▸ hx)
  refine ⟨fun x hx => hin x hx, σ.injective.injOn, fun z hz => ?_⟩
  refine ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩
  by_contra he
  exact he (show σ.symm z ∈ U from ((h _ he).symm.trans (σ.apply_symm_apply z)).symm ▸
    (show z ∈ U from hz))

private theorem contract_sameCycle (hij : σ i = j) {x y : V} (hx : x ≠ j) (hy : y ≠ j)
    (hxy : σ.SameCycle x y) : (σ * swap i j).SameCycle x y := by
  let τ := σ * swap i j
  let collapse (z : V) := if z = j then i else z
  have hstep (z : V) : τ.SameCycle (collapse z) (collapse (σ z)) := by
    by_cases hi : z = i
    · simp only [hi, collapse, hij, ite_true, ite_self]
      exact SameCycle.rfl
    have hsj : σ z ≠ j := fun he => hi (σ.injective (he.trans hij.symm))
    have he : τ (collapse z) = collapse (σ z) := by
      by_cases hj : z = j
      · simp only [τ, collapse, Perm.mul_apply, hj, ite_true, swap_apply_left,
          ite_eq_right (show σ j ≠ j from hj ▸ hsj)]
      · simp only [τ, collapse, Perm.mul_apply, ite_eq_right hj, ite_eq_right hsj,
          swap_apply_of_ne_of_ne hi hj]
    rw [← he]
    exact SameCycle.rfl.apply_right
  have hpow (n : ℕ) : τ.SameCycle x (collapse ((σ ^ n) x)) := by
    induction n with
    | zero =>
      simp only [pow_zero, one_apply, collapse, ite_eq_right hx]
      exact SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (hstep _)
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have h := hpow n
  simpa only [hn, collapse, ite_eq_right hy] using h

/-- Contract the selected arc, retaining its tail and bypassing its head. -/
theorem contract_mem_cyclesOn (hσ : σ ∈ cyclesOn U) (hi : i ∈ U) (hij : σ i = j) :
    σ * swap i j ∈ cyclesOn (U.erase j) := by
  obtain ⟨hc, hfix⟩ := mem_cyclesOn.mp hσ
  have hfix' (z : V) (hz : z ∉ U.erase j) : (σ * swap i j) z = z := by
    by_cases hj : z = j
    · simp [hj, hij]
    have hz' : z ∉ U := fun h => hz (mem_erase.mpr ⟨hj, h⟩)
    have hzi : z ≠ i := fun e => hz' (e ▸ hi)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzi hj, hfix _ hz']
  refine mem_cyclesOn.mpr ⟨⟨bijOn_of_fixes hfix', fun x hx y hy => ?_⟩, hfix'⟩
  obtain ⟨hxj, hxU⟩ := mem_erase.mp hx
  obtain ⟨hyj, hyU⟩ := mem_erase.mp hy
  exact contract_sameCycle hij hxj hyj (hc.2 hxU hyU)

/-- Insert the inactive point `j` after `i` in a smaller spanning cycle. -/
theorem extend_mem_cyclesOn (hσ : σ ∈ cyclesOn (U.erase j))
    (hi : i ∈ U.erase j) (hj : j ∈ U) : σ * swap i j ∈ cyclesOn U := by
  obtain ⟨hc, hfix⟩ := mem_cyclesOn.mp hσ
  have hfix' (z : V) (hz : z ∉ U) : (σ * swap i j) z = z := by
    have hzi : z ≠ i := fun e => hz (e ▸ (mem_erase.mp hi).2)
    have hzj : z ≠ j := fun e => hz (e ▸ hj)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzi hzj]
    exact hfix z fun h => hz (mem_erase.mp h).2
  have hne : ¬ σ.SameCycle i j := fun h =>
    (mem_erase.mp hi).1 (h.eq_of_right (hfix _ (notMem_erase _ _)))
  have hall (x : V) (hx : x ∈ U) : (σ * swap i j).SameCycle i x := by
    by_cases hxj : x = j
    · exact hxj.symm ▸ sameCycle_mul_swap_of_not_sameCycle hne
    exact sameCycle_mul_swap_of_sameCycle hne (hc.2 hi (mem_erase.mpr ⟨hxj, hx⟩))
  exact mem_cyclesOn.mpr ⟨⟨bijOn_of_fixes hfix',
    fun x hx y hy => (hall x hx).symm.trans (hall y hy)⟩, hfix'⟩

/-- Counting any single prescribed nondiagonal arc. -/
theorem card_cyclesOn_arc (hi : i ∈ U.erase j) (hj : j ∈ U) :
    #{σ ∈ cyclesOn U | σ i = j} = (cyclesOn (U.erase j)).card := by
  apply card_bij (fun σ _ => σ * swap i j)
  · intro σ h
    exact contract_mem_cyclesOn (mem_filter.mp h).1 (mem_erase.mp hi).2 (mem_filter.mp h).2
  · exact fun _ _ _ _ h => mul_right_cancel h
  · intro τ hτ
    refine ⟨τ * swap i j, mem_filter.mpr ⟨extend_mem_cyclesOn hτ hi hj, ?_⟩, ?_⟩
    · rw [Perm.mul_apply, swap_apply_left]
      exact (mem_cyclesOn.mp hτ).2 j (notMem_erase _ _)
    · simp only [mul_assoc, swap_mul_self, mul_one]

/-- There are exactly `(m - 1)!` cycles on an active block of size `m`,
including the empty and singleton conventions of `IsCycleOn`. -/
theorem card_cyclesOn (U : Finset V) : (cyclesOn U).card = (U.card - 1).factorial := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : 1 < U.card
    · obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < U.card)
      have hm : Set.MapsTo (fun σ : Perm V => σ.symm j) (cyclesOn U) (U.erase j) := by
        intro σ hσ
        have hc := (mem_cyclesOn.mp hσ).1
        have hinv := hc.inv
        exact mem_erase.mpr ⟨hinv.apply_ne (nontrivial_coe.mpr
          (one_lt_card_iff_nontrivial.mp hu)) hj, hinv.1.mapsTo hj⟩
      have hcard (i) (hi : i ∈ U.erase j) :
          #{σ ∈ cyclesOn U | σ.symm j = i} = (U.card - 1 - 1).factorial := by
        simp only [Equiv.symm_apply_eq, eq_comm (a := j)]
        rw [card_cyclesOn_arc hi hj, ih _ (erase_ssubset hj), card_erase_of_mem hj]
      rw [card_eq_sum_card_fiberwise hm, sum_congr rfl hcard, sum_const, smul_eq_mul,
        card_erase_of_mem hj]
      simpa only [show U.card - 1 - 1 + 1 = U.card - 1 by omega] using
        (Nat.factorial_succ (U.card - 1 - 1)).symm
    · have hle := Nat.le_of_not_gt hu
      have he : cyclesOn U = {1} := by
        ext σ
        rw [mem_cyclesOn, mem_singleton]
        constructor
        · rintro ⟨hc, hfix⟩
          exact Equiv.ext fun x => if hx : x ∈ U then card_le_one.mp hle _ (hc.1.mapsTo hx) _ hx
            else hfix _ hx
        · rintro rfl
          exact ⟨isCycleOn_one.mpr fun _ hx _ hy => card_le_one.mp hle _ hx _ hy, fun _ _ => rfl⟩
      rw [he, card_singleton, Nat.sub_eq_zero_of_le hle, Nat.factorial_zero]

end QGCT.BooleanSemantics
