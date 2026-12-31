module

public import QGCT.Masking.QueryVectorLongOrbit

/-!
# Exact rank distance of an involution from the identity in any characteristic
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

theorem half_bound [LinearOrder J] (w : I → J) (hw : Function.Injective w)
    (ρ : Equiv.Perm I) (h : Function.Involutive ρ) :
    (basisMap K ρ - 1).rank ≤ #{x | w x < w (ρ x)} := by
  let S := univ.filter fun x => w x < w (ρ x)
  let D := basisMap K ρ - 1
  let A := fun i : S => D.col i.val
  have hp (i : I) (hi : w i < w (ρ i)) : D.col i ∈ Submodule.span K (Set.range A) :=
    Submodule.subset_span ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩
  have hs : Submodule.span K (Set.range D.col) ≤ Submodule.span K (Set.range A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases lt_trichotomy (w i) (w (ρ i)) with he|he|he
    · exact hp i he
    · have hi : D.col i = 0 := by
        funext j
        change (basisMap K ρ - 1) j i = 0
        simp [Matrix.one_apply,←hw he]
      rw [hi]
      exact Submodule.zero_mem _
    have hi : D.col i = - D.col (ρ i) := by
      funext j
      change (basisMap K ρ - 1) j i = - (basisMap K ρ - 1) j (ρ i)
      simp [Matrix.one_apply,h i]
    rw [hi]
    exact Submodule.neg_mem _ (hp _ (by rw [h]; exact he))
  rw [← Matrix.finrank_span_range_col]
  apply (Submodule.finrank_mono hs).trans
  have hr := finrank_range_le_card (R:=K) A
  rw [Fintype.card_coe] at hr
  exact hr

theorem involution_rank (ρ : Equiv.Perm I) (h : Function.Involutive ρ) :
    2*(basisMap K ρ - 1).rank = #{x | x ≠ ρ x} := by
  let e := Fintype.equivFin I
  have hs := half_bound (K:=K) e e.injective ρ h
  have ht := half_bound (K:=K) (OrderDual.toDual ∘ e)
    (OrderDual.toDual.injective.comp e.injective) ρ h
  have hu : LabelSupport id ρ (basisMap K ρ) := by
    intro y x hx
    by_cases hy : y=ρ x
    · rw [hy,h];rfl
    exact (hx (by simp [hy])).elim
  have hh := hu.distance (Equiv.refl I)
  apply le_antisymm
  · rw [two_mul]
    apply (Nat.add_le_add hs ht).trans
    have hd : _root_.Disjoint (univ.filter fun x => e x < e (ρ x))
        (univ.filter fun x => (OrderDual.toDual ∘ e) x < (OrderDual.toDual ∘ e) (ρ x)) :=
      disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.not_gt (mem_filter.mp hy).2
    rw [← card_union_of_disjoint hd]
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
    rcases mem_union.mp hx with h₁|h₁
    · exact (mem_filter.mp h₁).2.ne (congrArg _ he)
    exact (mem_filter.mp h₁).2.ne (congrArg _ he)
  · change #{x | x ≠ ρ x} ≤ 2*(basisMap K ρ - 1).rank
    rw [← basisMap_id (R:=K) (X:=I)]
    convert hh using 1
    · congr 2
    · rfl

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
