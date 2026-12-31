module

public import QGCT.Masking.QueryClassicalSim

/-!
# Colocalization of unit vectors at one-norm one

Equality in the one-norm to Euclidean norm inequality forces a
unit vector to be a single computational basis state up to phase.
This applies to the initial vector and each gate column separately.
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

open Cycles (Policy GateCap Columns)

variable {I : Type} [Fintype I] [DecidableEq I] {v : EuclideanSpace ℂ I}

def Single (v : EuclideanSpace ℂ I) (i : I) :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • ket i

theorem single (hv : ‖v‖ = 1) (h : ∑ i, ‖v i‖ ≤ 1) : ∃ i, Single v i := by
  have hs : ∑ i, ‖v i‖^2 = 1 := by rw [← EuclideanSpace.norm_sq_eq,hv,one_pow]
  have hl (i : I) (_ : i ∈ univ) : ‖v i‖^2 ≤ ‖v i‖ := by
    rw [sq]
    exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le v i).trans_eq hv)
  have he := (sum_eq_sum_iff_of_le hl).mp
    (le_antisymm (sum_le_sum hl) (h.trans_eq hs.symm))
  have hh : ∃ i, v i ≠ 0 := by
    by_contra! hh
    simp [hh] at hs
  obtain ⟨i,hi⟩ := hh
  have hm : ‖v i‖ = 1 := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hi)
    rw [← sq,he _ (mem_univ _),mul_one]
  refine ⟨i,v i,hm,?_⟩
  apply PiLp.ext
  intro j
  by_cases hj : j = i
  · subst j; simp [ket]
  have hl := single_le_sum (f := fun k => ‖v k‖) (s := univ.erase i)
    (fun _ _ => norm_nonneg _) (mem_erase.mpr ⟨hj,mem_univ j⟩)
  have hu : ‖v j‖ ≤ 0 := by
    linarith [sum_erase_add univ (fun k => ‖v k‖) (mem_univ i)]
  simp [ket,hj,norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))]

theorem Single.prob_eq {i : I} (h : Single v i) (A : Module.End ℂ (EuclideanSpace ℂ I)) :
    prob A v = prob A (ket i) := by
  obtain ⟨z,hz,rfl⟩ := h
  rw [prob,prob,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    mul_comm _ z,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

theorem Single.gate {i j : I} (h : Single v i) (A : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (ha : Single (A (ket i)) j) : Single (A v) j := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,he⟩ := ha
  exact ⟨z*w,by rw [norm_mul,hz,hw,one_mul],by rw [map_smul,he,mul_smul]⟩

theorem column (A : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (ha : Columns A.toLinearEquiv.toLinearMap 1) (i : I) :
    ∃ j, Single (A (ket i)) j := by
  apply single (by rw [A.norm_map,norm_ket])
  have hh : ∑ j, ‖A (EuclideanSpace.basisFun I ℂ i) j‖ ≤ 1 := ha i
  rw [EuclideanSpace.basisFun_apply] at hh
  exact hh

abbrev Wire (n : ℕ) (Z : Type) := (BitString n × Z) × Bool

variable {n t : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

def update (i : Wire n Z) (b : Bool) : Wire n Z := (i.1,i.2 ^^ b)

theorem oracle (u : BooleanFunction n) (i : Wire n Z) :
    bitOracle Z u (ket i) = ket (update i (u i.1.1)) := by
  rw [bitOracle,flagUnitary,ket,EuclideanSpace.piLpCongrLeft_single]
  rfl

theorem Single.read {i : Wire n Z} {x : Space n Z} (h : Single x i) (u : BooleanFunction n) :
    Single (bitOracle Z u x) (update i (u i.1.1)) :=
  h.gate _ ⟨1,norm_one,by rw [oracle,one_smul]⟩

theorem route (A : Gates n Z) (h : Cycles.Controlled A (fun _ => 1) t) :
    ∃ M : ℕ → Wire n Z → Wire n Z, ∀ j < t, ∀ i, Single (A j (ket i)) (M j i) := by
  have hh (j : ℕ) (i : Wire n Z) : ∃ k, j < t → Single (A j (ket i)) k := by
    by_cases hj : j < t
    · obtain ⟨k,hk⟩ := column _ (h j hj).2 i
      exact ⟨k,fun _ => hk⟩
    exact ⟨i,fun hl => (hj hl).elim⟩
  choose M hm using hh
  exact ⟨M,fun j hj i => hm j i hj⟩

end Coherent.ClassicalPath

end QGCT.Masking
