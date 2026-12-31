module

public import QGCT.Masking.QueryVectorFrobenius

/-!
# Passing between differences and joint spaces of arithmetic operators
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

variable {W I J L : Type*} [Fintype W] [Fintype I] [Fintype J] [Fintype L]
    {P : I → Matrix W W ℂ} {R : J → Matrix W W ℂ} {Q : L → Matrix W W ℂ} {r : ℕ}

omit [Fintype W] in
theorem combination_join (P : I → Matrix W W ℂ) (R : J → Matrix W W ℂ)
    (u : I → ℂ) (v : J → ℂ) :
    combination (Sum.elim P R) (Sum.elim u v) = combination P u + combination R v := by
  rw [combination,Fintype.sum_sum_type]
  rfl

omit [Fintype W] in
theorem combination_sub (P R : I → Matrix W W ℂ) (u : I → ℂ) :
    combination (fun i => P i - R i) u = combination P u - combination R u := by
  simp only [combination,smul_sub,sum_sub_distrib]

omit [Fintype W] in
theorem OperatorDistance.difference {R : I → Matrix W W ℂ}
    (h : OperatorDistance r P (Sum.elim R Q)) :
    OperatorDistance r (fun i => P i - R i) Q := by
  intro u hu v
  rw [combination_sub,sub_sub,← combination_join]
  exact h u hu _

omit [Fintype W] in
theorem OperatorDistance.reverse {R : I → Matrix W W ℂ}
    (h : OperatorDistance r (fun i => P i - R i) Q) :
    OperatorDistance r (fun i => R i - P i) Q := by
  intro u hu v
  have hh := h (-u) (neg_ne_zero.mpr hu) v
  rw [combination_sub] at hh ⊢
  simpa only [combination,Pi.neg_apply,neg_smul,sum_neg_distrib,
    neg_sub_neg] using hh

theorem signs_table (F : BitString n → BitString j) : signsOf F = signedMatrix (table ℂ F) := by
  ext x i
  cases hx : F x i <;> norm_num [signsOf,table,Cube.row,signedMatrix,QGCT.Langlands.Arithmetic.phaseSign,hx]

def parallelPair (F : W → I → Bool) (G : W → J → Bool) (x : W) := Sum.elim (F x) (G x)

omit [Fintype W] [Fintype I] [Fintype J] in
theorem signs_pair (F : W → I → Bool) (G : W → J → Bool) :
    signsOf (parallelPair F G) = (signsOf F).fromCols (signsOf G) := by
  ext x i
  cases i <;> rfl

theorem signed_blocks {A : Matrix W I ℂ} {B : Matrix W J ℂ} {C : Matrix W L ℂ}
    (h : DistanceMod r A (B.fromCols (anchored C))) :
    DistanceMod r (signedMatrix A) ((signedMatrix B).fromCols (signedMatrix C)) := by
  rw [← signed_join]
  apply DistanceMod.signed
  apply h.shrink
  simp only [anchored,range_joint,sup_assoc,le_refl]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
