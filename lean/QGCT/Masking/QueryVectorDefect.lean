module

public import QGCT.Masking.QueryVectorSparseColumns
public import QGCT.Langlands.ArithmeticTransportCost

/-!
# Quantitative recovery from approximate tensor-row intertwiners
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

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

theorem frob_sparse (f : W → Bool) (x y : Q → W)
    (he : x ≠ fun i => y ((frob K p l)⁻¹ • i)) : (probeFrob h s f).val x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [probeFrob,CosetSection.induce_entry]
  exact prod_eq_zero (mem_univ i) (probeParameter_offDiagonal h f _ hi)

theorem defect_sparse (f g : W → Bool) (π : Equiv.Perm (Q → W)) (y : Q → W) :
    #{x | ((probeFrob h s f).val - (probeFrob h t g).val.submatrix π π) x y ≠ 0} ≤ 2 := by
  let z := fun y : Q → W => fun i => y ((frob K p l)⁻¹ • i)
  apply le_trans _ (card_le_two (a:=z y) (b:=π.symm (z (π y))))
  apply card_le_card
  intro x hx
  by_contra he
  have ha : x ≠ z y := fun hh => he (by rw [hh];simp)
  have hb : π x ≠ z (π y) := fun hh => he (by simp [← hh])
  apply (mem_filter.mp hx).2
  rw [Matrix.sub_apply,Matrix.submatrix_apply,frob_sparse h s f x y ha,
    frob_sparse h t g _ _ hb,sub_zero]

theorem diagonal_match (f g : W → Bool) (π : Equiv.Perm (Q → W)) (i : Q) (x : W)
    (he : (probeFrob h s f).val (fun _ => x) (fun _ => x) =
      (probeFrob h t g).val (π (fun _ => x)) (π (fun _ => x))) :
    f x = g (constantPart i π x) := by
  rw [probeFrob,induced_constant_diagonal,probeFrob] at he
  obtain ⟨w,hw⟩ := (induced_diagonal_ne_zero_iff h t g (π (fun _ => x))).mp
    (by rw [← he]; cases f x <;> simp [phaseSign])
  rw [hw, induced_constant_diagonal] at he
  have hi : constantPart i π x = w := congrFun hw i
  rw [hi]
  cases hf : f x <;> cases hg : g w <;> first | rfl | norm_num [phaseSign,hf,hg] at he

theorem permutation_errors (f g : W → Bool) (π : Equiv.Perm (Q → W)) (i : Q) :
    #{x | f x ≠ g (constantPart i π x)} ≤
      2*(basisMap ℂ π * (probeFrob h s f).val - (probeFrob h t g).val * basisMap ℂ π).rank := by
  let A := (probeFrob h s f).val
  let B := (probeFrob h t g).val
  have hr := (basisMap ℂ π * A - B * basisMap ℂ π).rank_submatrix_le_of_finite_width π id
  rw [perm_defect] at hr
  apply le_trans _ ((sparse_diag _ 2 (defect_sparse h s t f g π)).trans (Nat.mul_le_mul_left _ hr))
  apply card_le_card_of_injOn (fun x _ => x) _
    (show Function.Injective (fun x : W => fun _ : Q => x) from fun _ _ he => congrFun he i).injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hx).2 ?_⟩
  exact diagonal_match h s t f g π i x (sub_eq_zero.mp he)

theorem approximate_errors (f g : BooleanFunction n) (π : Equiv.Perm (Q → BitString n))
    (i : Q) (U : Matrix (Q → BitString n) (Q → BitString n) ℂ) :
    Noise.edits f (g ∘ constantPart i π) ≤
      2*(U * (probeFrob h s f).val - (probeFrob h t g).val * U).rank +
      4*(U-basisMap ℂ π).rank := by
  apply (permutation_errors h s t f g π i).trans
  apply (Nat.mul_le_mul_left _ (defect_bound _ _ U _)).trans
  exact le_of_eq (by ring)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
