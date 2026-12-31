module

public import QGCT.Quadrature.Fixed

/-!
# Deleting a label leaves a scalar term in the trace equations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {J : Type*} [LinearOrder J] [Fintype J]
open Langlands.Arithmetic
variable {W : Finset J} {m c : Finset J → ℂ} {a b : J} {p : ℕ}

/-- p is the number of already suppressed coordinates. -/
def Equations (W : Finset J) (p : ℕ) (m : Finset J → ℂ) : Prop :=
  ∀ L : List J, L.Pairwise (· < ·) → L.toFinset ⊆ W →
    expression W m L + p * m L.toFinset = 0

omit [Fintype J] in
theorem Equations.erase (h : Equations W p m) (ha : a ∈ W)
    (hv : ∀ A ⊆ W, a ∉ A → m (insert a A) = m A) :
    Equations (W.erase a) (p+1) m := by
  intro L hl hu
  have hw := hu.trans (erase_subset _ _)
  have ha' : a ∉ L.toFinset := fun e => (mem_erase.mp (hu e)).1 rfl
  have H := h L hl hw
  have eq : W.erase a \ L.toFinset = (W \ L.toFinset).erase a := by
    ext i; simp [and_assoc]
  unfold expression at H ⊢
  rw [← sum_erase_add (W \ L.toFinset) (fun i => m (insert i L.toFinset))
    (mem_sdiff.mpr ⟨ha,ha'⟩), hv _ hw ha'] at H
  rw [eq, Nat.cast_add, Nat.cast_one]
  linear_combination H

omit [Fintype J] in
theorem Equations.period (h : Equations W p m) (hp : p ≠ 1) (hw : W.Nonempty) :
    ∀ A ⊆ W, W.min' hw ∉ A → m (insert (W.min' hw) A) = m A := by
  let i := W.min' hw
  have aux : ∀ n, ∀ U : Finset J, U ⊆ W → i ∉ U → (W \ U).card = n →
      m (insert i U) = m U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU hi hn
      let L := U.sort (· ≤ ·)
      have e : L.toFinset = U := sort_toFinset _ _
      have hl : L.Pairwise (· < ·) := U.sortedLT_sort.pairwise
      have hj : (i :: L).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨fun j hm => ?_,hl⟩
        have hu : j ∈ U := e ▸ List.mem_toFinset.mpr hm
        exact lt_of_le_of_ne (min'_le W _ (hU hu)) (fun h => hi (h.symm ▸ hu))
      have h₁ := h L hl (by rwa [e])
      have h₂ := h (i :: L) hj (by rw [List.toFinset_cons,e]; exact insert_subset (min'_mem _ _) hU)
      have he (j : J) (hu : j ∈ (W \ U).erase i) :
          m (insert j (insert i U)) = m (insert j U) := by
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        rw [insert_comm]
        refine ih _ ?_ _ (insert_subset (mem_sdiff.mp hu).1 hU) (by simp [hi,hne.symm]) rfl
        rw [← hn, sdiff_insert]
        exact card_erase_lt_of_mem hu
      simp only [expression,tails,List.toFinset_cons,e,sdiff_insert] at h₁ h₂
      rw [sum_congr rfl he] at h₂
      rw [← sum_erase_add (W \ U) (fun j => m (insert j U))
        (mem_sdiff.mpr ⟨min'_mem W hw,hi⟩)] at h₁
      have hp' : (p : ℂ) ≠ 1 := by exact_mod_cast hp
      apply mul_left_cancel₀ (sub_ne_zero.mpr hp')
      linear_combination h₂ - h₁
  exact fun A hu hi => aux _ A hu hi rfl
end QGCT.Quadrature
