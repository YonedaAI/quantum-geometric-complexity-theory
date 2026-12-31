module

public import QGCT.Cycles.SatCloudRate

/-!
# Finite differences in an arbitrary abelian group

Fixing the leading bit preserves raw order. Taking the difference of
the two restrictions lowers the order by one, unless the difference
vanishes identically on the shorter slice.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


variable {A : Type*} [AddCommGroup A] {g : Word → A}

def tailPositions (S : Finset (Fin (n+1))) :=
  univ.filter fun i : Fin n => i.succ ∈ S

theorem tail_card (S : Finset (Fin (n+1))) :
    (tailPositions S).card ≤ (S.erase 0).card := by
  rw [← card_image_of_injective (tailPositions S) (Fin.succ_injective n)]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_erase.mpr ⟨Fin.succ_ne_zero _,(mem_filter.mp hj).2⟩

theorem tail_agree {S : Finset (Fin (n+1))} {x y : Word}
    (h : ∀ i ∈ tailPositions S, x[i.val]? = y[i.val]?) (b : Bool) :
    ∀ i ∈ S, (b::x)[i.val]? = (b::y)[i.val]? := by
  intro i hi
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i (mem_filter.mpr ⟨mem_univ _,hi⟩)

def difference (g : Word → A) (x : Word) := g (true::x) - g (false::x)

omit [AddCommGroup A] in
theorem Local.restrict (h : Local (n+1) k g) (b : Bool) :
    Local n k (fun x => g (b::x)) := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨tailPositions S,(tail_card S).trans ((card_le_card (erase_subset ..)).trans hs),
    fun x y hx hy ha => he _ _ (by simp [hx]) (by simp [hy]) (tail_agree ha b)⟩

theorem Local.diff (h : Local (n+1) k g) : Local n (k-1) (difference g) := by
  obtain ⟨S,hs,he⟩ := h
  by_cases h₀ : 0 ∈ S
  · refine ⟨tailPositions S,(tail_card S).trans ?_,fun x y hx hy ha => ?_⟩
    · rw [card_erase_of_mem h₀];omega
    exact congrArg₂ (· - ·)
      (he _ _ (by simp [hx]) (by simp [hy]) (tail_agree ha true))
      (he _ _ (by simp [hx]) (by simp [hy]) (tail_agree ha false))
  have hz (x : Word) (hx : x.length = n) : difference g x = 0 := by
    apply sub_eq_zero.mpr
    apply he _ _ (by simp [hx]) (by simp [hx])
    intro i hi
    cases i using Fin.cases with
    | zero => exact False.elim (h₀ hi)
    | succ j => rfl
  exact ⟨∅,by simp,fun x y hx hy _ => (hz x hx).trans (hz y hy).symm⟩

theorem Low.restrict (h : Low (n+1) k g) (b : Bool) :
    Low n k (fun x => g (b::x)) := by
  obtain ⟨t,a,ha,he⟩ := h
  exact ⟨_,fun i x => a i (b::x),fun i => (ha i).restrict b,
    fun x hx => he _ (by simp [hx])⟩

theorem Low.diff (h : Low (n+1) k g) : Low n (k-1) (difference g) := by
  obtain ⟨t,a,ha,he⟩ := h
  refine ⟨_,fun i => difference (a i),fun i => (ha i).diff,fun x hx => ?_⟩
  simp only [difference,he (true::x) (by simp [hx]),he (false::x) (by simp [hx]),
    sum_sub_distrib]

theorem Low.zero_order (h : Low n 0 g) {x y : Word} (hx : x.length = n) (hy : y.length = n) :
    g x = g y := by
  obtain ⟨t,a,ha,he⟩ := h
  rw [he _ hx,he _ hy]
  refine sum_congr rfl (fun i _ => ?_)
  obtain ⟨S,hs,hh⟩ := ha i
  rw [card_eq_zero.mp (by omega : S.card = 0)] at hh
  exact hh _ _ hx hy (by simp)


end CloudGeometry

end QGCT.Cycles
