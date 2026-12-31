module

public import QGCT.Masking.QueryVectorTransfers

/-!
# Counting isolated rows twice in a two-sparse matrix
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open Matrix
variable {I X : Type*} [Fintype I] [Fintype X] {K : Type*} [Field K]

/-- A row that belongs to both lists is charged twice. Whenever such a row
is nonzero in a column it is the only nonzero row in the column. -/
theorem sparse_twice (D : Matrix I I K) (a b : X → I)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hs : ∀ j, #{i | D i j ≠ 0} ≤ 2)
    (hd : ∀ x y j, a x = b y → D (a x) j ≠ 0 → ∀ z, D z j ≠ 0 → z = a x) :
    #{x | D (a x) (a x) ≠ 0} + #{x | D (b x) (b x) ≠ 0} ≤ 2*D.rank := by
  let f := Sum.elim a b
  let R := D.submatrix f id
  have ht (j) : #{i | R i j ≠ 0} ≤ 2 := by
    by_cases he : ∃ x y, a x = b y ∧ D (a x) j ≠ 0
    · obtain ⟨x,y,hxy,hx⟩ := he
      apply le_trans _ (card_le_two (a:=Sum.inl x) (b:=Sum.inr y))
      apply card_le_card
      intro i hi
      have hz := hd x y j hxy hx (f i) (mem_filter.mp hi).2
      cases i with
      | inl u => rw [ha (show a u = a x from hz)];simp
      | inr u => rw [hb (show b u = b y from hz.trans hxy)];simp
    apply le_trans _ (hs j)
    apply card_le_card_of_injOn f
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    rintro (x|x) hx (y|y) hy hxy
    · exact congrArg Sum.inl (ha hxy)
    · exact (he ⟨x,y,hxy,(mem_filter.mp hx).2⟩).elim
    · exact (he ⟨y,x,hxy.symm,(mem_filter.mp hy).2⟩).elim
    exact congrArg Sum.inr (hb hxy)
  apply le_trans _ ((sparse_rows R 2 ht).trans (Nat.mul_le_mul_left _
    (D.rank_submatrix_le_of_finite_width f id)))
  rw [← card_disjSum]
  apply card_le_card
  rintro (x|x) hx
  · exact mem_filter.mpr ⟨mem_univ _,a x,(mem_filter.mp (inl_mem_disjSum.mp hx)).2⟩
  exact mem_filter.mpr ⟨mem_univ _,b x,(mem_filter.mp (inr_mem_disjSum.mp hx)).2⟩

omit [Fintype I] in
/-- The two lists of fixed points miss equally many diagonal entries. -/
theorem equal_failures (D : Matrix I I K) (a b : X → I)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hl : ∀ x, D (a x) (a x) = 0 → ∃ y, b y = a x)
    (hr : ∀ y, D (b y) (b y) = 0 → ∃ x, a x = b y) :
    #{x | D (a x) (a x) ≠ 0} = #{x | D (b x) (b x) ≠ 0} := by
  have he : ({x | D (a x) (a x) = 0} : Finset X).image a =
      ({x | D (b x) (b x) = 0} : Finset X).image b := by
    ext i
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have hu := (mem_filter.mp hx).2
      obtain ⟨y,hy⟩ := hl x hu
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [hy]; exact hu⟩,hy⟩
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hu := (mem_filter.mp hx).2
    obtain ⟨y,hy⟩ := hr x hu
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [hy]; exact hu⟩,hy⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ ha, card_image_of_injective _ hb] at hc
  have h₁ := card_filter_add_card_filter_not (s:=univ) (fun x => D (a x) (a x) = 0)
  have h₂ := card_filter_add_card_filter_not (s:=univ) (fun x => D (b x) (b x) = 0)
  simp only [Ne] at *
  omega

theorem diagonal_failures (D : Matrix I I K) (a b : X → I)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hl : ∀ x, D (a x) (a x) = 0 → ∃ y, b y = a x)
    (hr : ∀ y, D (b y) (b y) = 0 → ∃ x, a x = b y)
    (hs : ∀ j, #{i | D i j ≠ 0} ≤ 2)
    (hd : ∀ x y j, a x = b y → D (a x) j ≠ 0 → ∀ z, D z j ≠ 0 → z = a x) :
    #{x | D (a x) (a x) ≠ 0} ≤ D.rank := by
  have h₁ := sparse_twice D a b ha hb hs hd
  rw [← equal_failures D a b ha hb hl hr] at h₁
  omega

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
