module

public import QGCT.Masking.QueryVectorPhaseBound

/-!
# Reading active-slot phases from raw and relative Frobenius matrices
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
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


theorem relative_diag (f : BooleanFunction n) :
    (relativeFrob h s f).val = diagonal (phase f (activeSlots h s)) := by
  ext x y
  rw [diagonal_apply]
  have he := operator_encoding h s (fun x (_ : Unit) => f x) x y ()
  by_cases hxy : x=y
  · rw [ite_eq_left hxy] at he ⊢
    exact he
  rw [ite_eq_right hxy] at he ⊢
  exact he

theorem frob_entry (f : BooleanFunction n) (x y : V) :
    (probeFrob h s f).val x y =
      if x = (fun i => y ((frob K p l)⁻¹ • i)) then phase f (activeSlots h s) x else 0 := by
  split
  · rename_i he
    rw [probeFrob,CosetSection.induce_entry,phase,QGCT.Langlands.Arithmetic.walsh,
      activeSlots,prod_filter]
    apply prod_congr rfl
    intro i _
    rw [← show x i = y ((frob K p l)⁻¹ • i) from congrFun he i,probeParameter_active]
    split <;> simp [Phase.matrix,phaseSign]
  exact frob_sparse h s f _ _ (by assumption)

theorem relative_mismatch (f g : BooleanFunction n) (ρ : Equiv.Perm V) :
    #{z | phase f (activeSlots h s) z ≠ phase g (activeSlots h t) (ρ z)} =
      ((relativeFrob h s f).val - (relativeFrob h t g).val.submatrix ρ ρ).rank := by
  rw [relative_diag,relative_diag]
  have he : (diagonal (phase g (activeSlots h t))).submatrix ρ ρ =
      diagonal (phase g (activeSlots h t) ∘ ρ) := by
    ext x y
    simp [diagonal_apply]
  rw [he,Matrix.diagonal_sub,Matrix.rank_diagonal,Fintype.card_subtype]
  simp only [ne_eq,sub_eq_zero,Function.comp_apply]

theorem raw_mismatch (f g : BooleanFunction n) (ρ : Equiv.Perm V) :
    #{z | phase f (activeSlots h s) z ≠ phase g (activeSlots h t) (ρ z)} ≤
      2*((probeFrob h s f).val - (probeFrob h t g).val.submatrix ρ ρ).rank := by
  apply le_trans _ (sparse_rows _ _ (defect_sparse h s t f g ρ))
  apply card_le_card
  intro z hz
  let y := fun i : Q => z ((frob K p l) • i)
  refine mem_filter.mpr ⟨mem_univ _,y,?_⟩
  rw [Matrix.sub_apply,Matrix.submatrix_apply,frob_entry,frob_entry,
    ite_eq_left (show z = (fun i => y ((frob K p l)⁻¹ • i)) by funext i;simp [y])]
  split
  · exact sub_ne_zero.mpr (mem_filter.mp hz).2
  obtain ⟨b,hb⟩ := phase_const f (activeSlots h s) z
  rw [sub_zero,hb]
  cases b <;> norm_num [phaseSign]

def relativeLoss (f g : BooleanFunction n) (π : Equiv.Perm V) (U : Matrix V V ℂ) :=
  (U * (relativeFrob h s f).val - (relativeFrob h t g).val * U).rank + 2*(U-basisMap ℂ π).rank

theorem phase_loss (f g : BooleanFunction n) (ρ : Equiv.Perm V) (U : Matrix V V ℂ) :
    #{z | phase f (activeSlots h s) z ≠ phase g (activeSlots h t) (ρ z)} ≤
      relativeLoss h s t f g ρ U ∧
    #{z | phase f (activeSlots h s) z ≠ phase g (activeSlots h t) (ρ z)} ≤
      2*transferLoss h s t f g ρ U := by
  have hh (A B : Matrix V V ℂ) : (A-B.submatrix ρ ρ).rank ≤
      (U*A-B*U).rank + 2*(U-basisMap ℂ ρ).rank := by
    rw [← perm_defect]
    exact (rank_submatrix_le_of_finite_width _ _ _).trans (defect_bound _ _ U _)
  exact ⟨(relative_mismatch h s t f g ρ).trans_le (hh _ _),
    (raw_mismatch h s t f g ρ).trans (Nat.mul_le_mul_left _ (hh _ _))⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
