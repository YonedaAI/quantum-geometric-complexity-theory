module

public import QGCT.Catalog.AuxiliaryDistance
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# A single neighboring pair of input wires suffices

Break the prefix rotations into adjacent transpositions. Subadditivity
gives an explicit binomial-factor comparison for a single transposition
or the identity, with the same additive quadratic cost.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

/-- Include the identity so the claim holds for zero and one input. -/
def Near (σ : Equiv.Perm (Fin m)) :=
  σ = 1 ∨ ∃ i j : Fin m, j.val = i.val + 1 ∧ σ = Equiv.swap i j

theorem Near.involution {σ : Equiv.Perm (Fin m)} (h : Near σ) : σ.symm = σ := by
  rcases h with rfl|⟨i,j,_,rfl⟩
  · rfl
  exact Equiv.symm_swap _ _

theorem Near.outside {σ : Equiv.Perm (Fin m)} (h : Near σ) :
    ∃ a : ℕ, ∀ i, i.val ≠ a → i.val ≠ a+1 → σ i = i := by
  rcases h with rfl|⟨i,j,hj,rfl⟩
  · exact ⟨0,fun _ _ _ => rfl⟩
  refine ⟨i.val,fun k h₁ h₂ => Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩ <;> omega

theorem cycle_step (i j : Fin m) (hj : j.val = i.val + 1) :
    j.cycleRange = i.cycleRange * Equiv.swap i j := by
  have := i.neZero
  have hij : i < j := by omega
  ext t
  rw [Equiv.Perm.mul_apply]
  rcases lt_trichotomy t i with h|rfl|h
  · rw [Equiv.swap_apply_of_ne_of_ne h.ne (h.trans hij).ne]
    rw [Fin.coe_cycleRange_of_lt h,Fin.coe_cycleRange_of_lt (h.trans hij)]
  · rw [Equiv.swap_apply_left,Fin.cycleRange_of_gt hij,Fin.coe_cycleRange_of_lt hij,hj]
  by_cases ht : t = j
  · subst t
    rw [Equiv.swap_apply_right,Fin.cycleRange_self,Fin.cycleRange_self]
  rw [Equiv.swap_apply_of_ne_of_ne h.ne' ht,Fin.cycleRange_of_gt h,
    Fin.cycleRange_of_gt (show j < t by omega)]

theorem charge_step (f : BooleanFunction m) (i j : Fin m) (hj : j.val = i.val+1) :
    charge f j ≤ displacement f (Equiv.swap i j) + charge f i := by
  change displacement f j.cycleRange⁻¹ ≤
    displacement f (Equiv.swap i j) + displacement f i.cycleRange⁻¹
  rw [cycle_step i j hj,mul_inv_rev,show (Equiv.swap i j)⁻¹ = Equiv.swap i j from Equiv.symm_swap i j]
  exact displacement_mul _ _ _

theorem charge_adjacent (f : BooleanFunction m)
    (h : ∀ σ, Near σ → displacement f σ ≤ k) (j : Fin m) :
    charge f j ≤ j.val * k := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero =>
    change displacement f (Fin.cycleRange ⟨0,hj⟩).symm ≤ _
    rw [Fin.cycleRange_mk_zero]
    exact (displacement_one f).le.trans (Nat.zero_le _)
  | succ j ih =>
    let i : Fin m := ⟨j,by omega⟩
    let u : Fin m := ⟨j+1,hj⟩
    refine (charge_step f i u rfl).trans ?_
    have hd := h (Equiv.swap i u) (Or.inr ⟨i,u,rfl,rfl⟩)
    change _ ≤ (j+1) * k
    rw [Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih i.isLt) hd

def swaps (m : ℕ) := m*(m-1)/2

theorem swaps_le (m : ℕ) : swaps m ≤ m*m :=
  (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le _ _))

theorem adjacent_bound (f : BooleanFunction m)
    (h : ∀ σ, Near σ → displacement f σ ≤ k) :
    complexity interpretation (single f) ≤ swaps m * k + overhead m := by
  apply (sum_bound f).trans
  apply Nat.add_le_add_right
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => charge_adjacent f h i)).trans
  have he : (∑ i : Fin m, i.val) = swaps m := by
    rw [Fin.sum_univ_eq_sum_range (fun n => n),Finset.sum_range_id]
    rfl
  rw [← Finset.sum_mul,he]

theorem one_adjacent (f : BooleanFunction m) :
    ∃ σ, Near σ ∧ complexity interpretation (single f) ≤
      swaps m * displacement f σ + overhead m := by
  let A := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => Near σ)
  have hn : A.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩
  obtain ⟨σ,hσ,hm⟩ := Finset.exists_max_image A (displacement f) hn
  exact ⟨σ,(Finset.mem_filter.mp hσ).2,adjacent_bound f (fun τ ht =>
    hm τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))⟩

end Auxiliary

end QGCT.Catalog
