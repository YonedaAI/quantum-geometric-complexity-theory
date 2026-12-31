module

public import QGCT.Gap.LocalEdges

/-!
# Two-coordinate boundary counts

If a wire uses at most two bits, at most half of a square of input
values makes the wire both locally sensitive and nonforcing. This
bound remains valid after conditioning on any test independent of
these bits. Repeating a coordinate is allowed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n : ℕ} {f g : BooleanFunction n} {i j : Fin n}

@[simp] theorem flip_twice (x : BitString n) (i : Fin n) :
    flipAt (flipAt x i) i = x := by simp [flipAt]

theorem flip_comm (x : BitString n) (i j : Fin n) :
    flipAt (flipAt x i) j = flipAt (flipAt x j) i := by
  by_cases he : i = j
  · subst i; rfl
  simp only [flipAt,Function.update_of_ne he,Function.update_of_ne (Ne.symm he),Function.update_comm he]

theorem flip_sum (i : Fin n) (p : BitString n → ℕ) : ∑ x, p (flipAt x i) = ∑ x, p x :=
  Equiv.sum_comp (Function.Involutive.toPerm (fun x : BitString n => flipAt x i)
    (fun x => flip_twice x i)) p

theorem insensitive (hi : i ∉ support f) (x : BitString n) : f (flipAt x i) = f x := by
  by_contra he
  exact hi (mem_support.mpr ⟨x,he⟩)

theorem ready_eq (a : Bool) (hi : i ∉ support f) (x : BitString n) :
    ready a f (flipAt x i) ↔ ready a f x := by
  simp only [ready,changes,flip_comm x i,insensitive hi]

theorem support_pair (h : (support f).card ≤ 2) (hh : (support f).Nonempty) :
    ∃ i ∈ support f, ∃ j ∈ support f, support f ⊆ {i,j} := by
  obtain ⟨i,hi⟩ := hh
  have hl : ((support f).erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  refine ⟨i,hi,?_⟩
  by_cases he : ((support f).erase i).Nonempty
  · obtain ⟨j,hj⟩ := he
    refine ⟨j,(mem_erase.mp hj).2,?_⟩
    intro k hk
    by_cases hki : k = i
    · exact mem_insert.mpr (Or.inl hki)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      (card_le_one.mp hl _ (mem_erase.mpr ⟨hki,hk⟩) _ hj)))
  refine ⟨i,hi,?_⟩
  intro k hk
  have hki : k = i := by_contra fun hu => he ⟨k,mem_erase.mpr ⟨hu,hk⟩⟩
  exact mem_insert.mpr (Or.inl hki)

def point (P : Prop) := if P then (1:ℕ) else 0

def edgePoint (a x y z : Bool) := point (x ≠ a ∧ (y ≠ x ∨ z ≠ x))

theorem square (a x y z w : Bool) :
    edgePoint a x y z + edgePoint a y x w + edgePoint a z w x + edgePoint a w z y ≤ 2 := by
  cases a <;> cases x <;> cases y <;> cases z <;> cases w <;> simp [edgePoint,point]

theorem edge_eq (a : Bool) (h : support f ⊆ {i,j}) (x : BitString n) :
    point (ready a f x) = edgePoint a (f x) (f (flipAt x i)) (f (flipAt x j)) := by
  have he : (∃ k, changes x f k) ↔ changes x f i ∨ changes x f j := by
    constructor
    · rintro ⟨k,hk⟩
      rcases mem_insert.mp (h (mem_support.mpr ⟨x,hk⟩)) with rfl | hkj
      · exact Or.inl hk
      exact Or.inr (mem_singleton.mp hkj ▸ hk)
    rintro (hi | hj)
    · exact ⟨i,hi⟩
    exact ⟨j,hj⟩
  rw [ready,he]
  rfl

theorem square_count (a : Bool) (h : support f ⊆ {i,j}) (x : BitString n) :
    point (ready a f x) + point (ready a f (flipAt x i)) + point (ready a f (flipAt x j)) +
      point (ready a f (flipAt (flipAt x i) j)) ≤ 2 := by
  simp only [edge_eq a h,flip_twice,flip_comm x j i,flip_comm (flipAt x i) j i]
  exact square _ _ _ _ _

end QGCT.Gap.Slices.LocalCoverage
