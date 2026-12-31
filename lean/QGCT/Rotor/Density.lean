module

public import QGCT.Rotor.Arithmetic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Density from a fixed rational gate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion

namespace QGCT.Rotor

theorem orbit_dense : DenseRange (fun n : ℕ => step ^ n) := by
  apply denseRange_zpow_iff_pow.mp
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  obtain ⟨a,ha⟩ := e.surjective step
  have he : AddCircle.toCircle a = step := by
    simpa only [e,AddCircle.homeomorphCircle_apply] using ha
  have ho : addOrderOf a = 0 := by
    by_contra hn
    apply primitive _ hn
    rw [← he,← AddCircle.toCircle_nsmul,addOrderOf_nsmul_eq_zero,AddCircle.toCircle_zero]
  have hd := e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ho) e.continuous
  simpa only [Function.comp_def,e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul,he]
    using hd

theorem dense : DenseRange point := by
  have hs : Function.Surjective (fun z : Circle => z * step) :=
    fun z => ⟨z/step,div_mul_cancel _ _⟩
  unfold point
  simpa only [Function.comp_def,← pow_succ] using
    hs.denseRange.comp orbit_dense (continuous_id.mul continuous_const)

theorem real_part {x : ℝ} (h : |x| ≤ 1) : ∃ z : Circle, (z : ℂ).re = x := by
  let z : ℂ := x + ↑(Real.sqrt (1-x^2)) * Complex.I
  have hr : z.re = x := by simp [z]
  have hi : z.im = Real.sqrt (1-x^2) := by simp [z]
  have hz : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi,← sq,← sq,
      Real.sq_sqrt (by nlinarith [sq_abs x,abs_nonneg x])]
    ring
  exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg z])⟩,hr⟩

theorem full {S : Set ℝ} (hs : IsClosed S) (hm : ∀ n, cosine n ∈ S) {x : ℝ} (hx : |x| ≤ 1) :
    x ∈ S := by
  let f (z : Circle) := (z : ℂ).re
  have hf : Continuous f := Complex.continuous_re.comp continuous_subtypeVal
  obtain ⟨z,hz⟩ := real_part hx
  rw [← hz]
  have h₁ : Set.range point ⊆ f ⁻¹' S := by
    rintro _ ⟨n,rfl⟩
    exact hm n
  exact (closure_minimal h₁ (hs.preimage hf)) (dense z)

end QGCT.Rotor
