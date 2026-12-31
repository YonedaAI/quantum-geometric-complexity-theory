module

public import QGCT.Masking.QueryClassicalBranch

/-!
# An adaptive bound for sesquilinear combinations

A single full decision tree has variation at least the maximum over
the finitely many witness policies used for the matrix entries.
Expanding an input pair costs only its two coordinate one-norms.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open Cslib.Quantum (ket norm_ket)
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy)

variable {I : Type} [Fintype I] {n d : ℕ} {B : ℝ}

theorem response_linear {J : Type} [Fintype J] (R : J → BooleanFunction n) (w : J → ℝ)
    (c : I → ℂ) (F : I → BooleanFunction n → ℂ) :
    response R w (fun x => ∑ i, c i * F i x) = ∑ i, c i * response R w (F i) := by
  unfold response
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem PathBound.linear (hB : 0 ≤ B) (c : I → ℂ) {F : I → BooleanFunction n → ℂ}
    (h : ∀ i, PathBound d B (F i)) :
    PathBound d ((∑ i, ‖c i‖)*B) (fun x => ∑ i, c i * F i x) := by
  intro J _ R w
  choose P hp using fun i => h i J R w
  have hh : ∃ Q : Policy n d, ∀ i, variation R w (P i) ≤ variation R w Q := by
    cases isEmpty_or_nonempty I with
    | inl he => exact ⟨Policy.fixed (fun _ => origin n),fun i => isEmptyElim i⟩
    | inr he =>
      obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => variation R w (P i)) univ_nonempty
      exact ⟨P a,fun i => ha i (mem_univ _)⟩
  obtain ⟨Q,hq⟩ := hh
  refine ⟨Q,?_⟩
  rw [response_linear,mul_assoc,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((hp i).trans (mul_le_mul_of_nonneg_left (hq i) hB)) (norm_nonneg _)

variable [DecidableEq I]

def mass (x : EuclideanSpace ℂ I) := ∑ i, ‖x i‖

omit [DecidableEq I] in
theorem mass_nonneg (x : EuclideanSpace ℂ I) : 0 ≤ mass x := sum_nonneg fun _ _ => norm_nonneg _

theorem expand (x : EuclideanSpace ℂ I) : x = ∑ i, x i • ket i := by
  simpa only [ket,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun I ℂ).sum_repr x).symm

theorem PathBound.pair (hB : 0 ≤ B) (M N : BooleanFunction n → Module.End ℂ (EuclideanSpace ℂ I))
    (h : ∀ i j : I, PathBound d B (fun f => inner ℂ (M f (ket i)) (N f (ket j))))
    (x y : EuclideanSpace ℂ I) :
    PathBound d (mass x * mass y * B) (fun f => inner ℂ (M f x) (N f y)) := by
  have hh (i : I) : PathBound d (mass y * B) (fun f => inner ℂ (M f (ket i)) (N f y)) := by
    have he (f : BooleanFunction n) : inner ℂ (M f (ket i)) (N f y) =
        ∑ j, y j * inner ℂ (M f (ket i)) (N f (ket j)) := by
      conv_lhs => rw [expand y]
      simp only [map_sum,map_smul,inner_sum,inner_smul_right]
    simp_rw [he]
    exact PathBound.linear hB (fun j => y j) (h i)
  have he (f : BooleanFunction n) : inner ℂ (M f x) (N f y) =
      ∑ i, (starRingEnd ℂ) (x i) * inner ℂ (M f (ket i)) (N f y) := by
    conv_lhs => rw [expand x]
    simp only [map_sum,map_smul,sum_inner,inner_smul_left]
  simp_rw [he]
  rw [mul_assoc]
  simpa only [Complex.norm_conj,mass] using PathBound.linear (mul_nonneg (mass_nonneg y) hB)
    (fun i => (starRingEnd ℂ) (x i)) hh

end Coherent.ClassicalPath

end QGCT.Masking
