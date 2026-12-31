module

public import QGCT.Masking.QueryVectorGLDecomposition

/-!
# Arbitrary input and output mixing within every label class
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

variable [Fintype J] [DecidableEq J]

/-- A dense change on the source side need only preserve the source labels.
The eligible block list on the target side can vary with the intermediate column. -/
theorem LabelSupport.through (hu : LabelSupport F G U.val)
    (S : Finset I) (A : I → Finset J)
    {Y Z : Matrix I I K} (hZ : LabelSupport F F Z)
    (hm : ∀ i ∈ S, F i ∉ A i)
    (hy : ∀ i ∈ S, ∀ y, Y y i ≠ 0 → G y ∈ A i) :
    ∑ i ∈ S, (1:ℝ)/((#(A i):ℝ)+1) ≤ (U.val-Y*Z).rank := by
  let B := fun i => vecMulVec (Y.col i) (Z i)
  have he : (∑ i, B i) = Y*Z := by
    ext y x
    rw [Matrix.sum_apply,Matrix.mul_apply]
    rfl
  have hb (i) (hi : i∈S) (x y) (h : B i y x ≠ 0) : F x = F i ∧ G y ∈ A i := by
    change Y y i * Z i x ≠ 0 at h
    exact ⟨hZ i x (right_ne_zero_of_mul h),hy i hi y (left_ne_zero_of_mul h)⟩
  have hh := hu.decomposition S F A B (fun _ => 1) (fun _ => rank_vecMulVec_le ..) hm hb
  rw [he] at hh
  simp only [Nat.cast_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  linarith only [hh]

theorem LabelSupport.dense (hu : LabelSupport F G U.val)
    (S : Finset I) (A : I → Finset J)
    {Y Z : Matrix I I K} (hY : LabelSupport G G Y) (hZ : LabelSupport F F Z)
    (hm : ∀ x ∈ S, F x ∉ A x)
    (hv : ∀ x ∈ S, ∀ y, V y x ≠ 0 → G y ∈ A x)
    (ha : ∀ x ∈ S, #(A x) ≤ m) :
    #S ≤ (m+1)*(U.val-Y*V*Z).rank := by
  have hx (i) (hi : i∈S) (y) (hy : (Y*V) y i ≠ 0) : G y ∈ A i := by
    rw [Matrix.mul_apply] at hy
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hy
    rw [← hY y z (left_ne_zero_of_mul hz)]
    exact hv i hi z (right_ne_zero_of_mul hz)
  have ht := hu.through S A hZ hm hx
  have hh : (#S:ℝ) * (1/((m:ℝ)+1)) ≤ (U.val-Y*V*Z).rank := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) ht
    intro x h
    gcongr
    exact ha x h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at hh
  exact_mod_cast hh


variable {L : Type*} [Fintype L] {e : L → Equiv.Perm I}

theorem LabelSupport.dense_cover (hu : LabelSupport F G U.val) (hv : Covered e V)
    {Y Z : Matrix I I K} (hY : LabelSupport G G Y) (hZ : LabelSupport F F Z) :
    Fintype.card I ≤ (Fintype.card L+1)*(U.val-Y*V*Z).rank +
      ∑ i, #{x | F x = G (e i x)} := by
  let A := fun x => univ.image (fun i => G (e i x))
  let X := univ.filter fun x => F x ∉ A x
  let B := fun i => univ.filter fun x => F x = G (e i x)
  have hX : #X ≤ (Fintype.card L+1)*(U.val-Y*V*Z).rank := by
    apply hu.dense X A hY hZ (fun _ hx => (mem_filter.mp hx).2)
    · intro x _ y hy
      obtain ⟨i,rfl⟩ := hv y x hy
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    intro x _
    exact card_image_le.trans (card_univ.le)
  have hs : univ ⊆ X ∪ univ.biUnion B := by
    intro x _
    by_cases hx : F x ∈ A x
    · obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi.symm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  rw [← card_univ]
  exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add hX card_biUnion_le)

theorem LabelSupport.dense_cover_bound [Nonempty I]
    (hu : LabelSupport F G U.val) (hv : Covered e V)
    {Y Z : Matrix I I K} (hY : LabelSupport G G Y) (hZ : LabelSupport F F Z)
    (hc : ∀ i, frequency (fun x => F x = G (e i x)) ^ 2 ≤ ε) :
    (1 - Fintype.card L * Real.sqrt ε) * (Fintype.card I:ℝ) ≤
      (Fintype.card L+1:ℝ)*(U.val-Y*V*Z).rank := by
  have hh (i : L) : (#{x | F x = G (e i x)} : ℝ) ≤ Real.sqrt ε * (Fintype.card I:ℝ) :=
    (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=I))).mp (Real.le_sqrt_of_sq_le (hc i))
  have ht := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  have he := Nat.cast_le (α:=ℝ) |>.mpr (hu.dense_cover hv hY hZ)
  push_cast at he
  linarith only [ht,he]

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
