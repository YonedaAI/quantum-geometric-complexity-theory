module

public import QGCT.Masking.QueryVectorGLProduct

/-!
# Reference operators supported on unions of permutation graphs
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

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

variable {L : Type*}

/-- We charge only a menu of possible images for each column. The actual
entries may be arbitrary, and an arbitrary subset of entries can be missing. -/
def Covered (e : L → Equiv.Perm I) (V : Matrix I I K) :=
  ∀ y x, V y x ≠ 0 → ∃ l, y = e l x

omit [Fintype I] [DecidableEq I] in
theorem Covered.add {M : Type*} {e : L → Equiv.Perm I} {f : M → Equiv.Perm I}
    {W : Matrix I I K} (h : Covered e V) (h' : Covered f W) :
    Covered (Sum.elim e f) (V+W) := by
  intro y x he
  by_cases hv : V y x = 0
  · obtain ⟨i,hi⟩ := h' y x (by simpa [hv] using he)
    exact ⟨.inr i,hi⟩
  obtain ⟨i,hi⟩ := h y x hv
  exact ⟨.inl i,hi⟩

omit [DecidableEq I] in
theorem Covered.mul {M : Type*} {e : L → Equiv.Perm I} {f : M → Equiv.Perm I}
    {W : Matrix I I K} (h : Covered e V) (h' : Covered f W) :
    Covered (fun p : L × M => e p.1 * f p.2) (V*W) := by
  intro y x he
  rw [Matrix.mul_apply] at he
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨i,hi⟩ := h y z (left_ne_zero_of_mul hz)
  obtain ⟨j,hj⟩ := h' z x (right_ne_zero_of_mul hz)
  exact ⟨(i,j),hi.trans (congrArg (e i) hj)⟩

variable [Fintype J] [DecidableEq J] [Fintype L] {e : L → Equiv.Perm I}

theorem LabelSupport.cover (hu : LabelSupport F G U.val) (hv : Covered e V) :
    Fintype.card I ≤ (Fintype.card L+1)*(U.val-V).rank +
      ∑ i, #{x | F x = G (e i x)} := by
  let A := fun x => univ.image (fun i => G (e i x))
  let X := univ.filter fun x => F x ∉ A x
  let Y := fun i => univ.filter fun x => F x = G (e i x)
  have hX : #X ≤ (Fintype.card L+1)*(U.val-V).rank := by
    apply hu.bounded X A (fun _ hx => (mem_filter.mp hx).2)
    · intro x _ y hy
      obtain ⟨i,rfl⟩ := hv y x hy
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    intro x _
    exact card_image_le.trans (card_univ.le)
  have hs : univ ⊆ X ∪ univ.biUnion Y := by
    intro x _
    by_cases hx : F x ∈ A x
    · obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi.symm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  rw [← card_univ]
  exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add hX card_biUnion_le)

theorem LabelSupport.cover_bound [Nonempty I]
    (hu : LabelSupport F G U.val) (hv : Covered e V)
    (hc : ∀ i, frequency (fun x => F x = G (e i x)) ^ 2 ≤ ε) :
    (1 - Fintype.card L * Real.sqrt ε) * (Fintype.card I:ℝ) ≤
      (Fintype.card L+1:ℝ)*(U.val-V).rank := by
  have hh (i : L) : (#{x | F x = G (e i x)} : ℝ) ≤ Real.sqrt ε * (Fintype.card I:ℝ) :=
    (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=I))).mp (Real.le_sqrt_of_sq_le (hc i))
  have ht := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  have he := Nat.cast_le (α:=ℝ) |>.mpr (hu.cover hv)
  push_cast at he
  linarith only [ht,he]

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
