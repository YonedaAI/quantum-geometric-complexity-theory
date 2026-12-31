module

public import QGCT.Control.Diagonal

/-!
# An infinite order gate supplies every diagonal phase
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

theorem circle_density (z : Circle) (hn : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) :
    DenseRange (fun n : ℕ => z ^ n) := by
  apply denseRange_zpow_iff_pow.mp
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  obtain ⟨a,ha⟩ := e.surjective z
  have he : AddCircle.toCircle a = z := by
    simpa only [e,AddCircle.homeomorphCircle_apply] using ha
  have ho : addOrderOf a = 0 := by
    by_contra h
    apply hn (addOrderOf a) (Nat.pos_of_ne_zero h)
    rw [← he,← AddCircle.toCircle_nsmul,addOrderOf_nsmul_eq_zero,AddCircle.toCircle_zero]
  have hd := e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ho) e.continuous
  simpa only [Function.comp_def,e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul,he]
    using hd

theorem continuous_axis : Continuous (fun z : Circle => axis z) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [axis,frame] <;> fun_prop

theorem closed_axis {S : Submonoid Spin} (hc : IsClosed (S : Set Spin)) {z : ℂ} (hz : ‖z‖ = 1)
    (hn : ¬ Returns (axis z)) (hm : axis z ∈ S) : ContainsAxis S := by
  let u : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  have hd : DenseRange (fun n : ℕ => u ^ n) := by
    apply circle_density
    intro n hp he
    have hq : z^n = 1 := congrArg (fun x : Circle => (x:ℂ)) he
    exact hn ⟨n,hp,by rw [axis_pow,hq,axis_one]⟩
  intro t ht
  let w : Circle := ⟨t,mem_sphere_zero_iff_norm.mpr ht⟩
  refine hd.induction_on (p := fun x => axis (x:ℂ) ∈ S) w
    (hc.preimage continuous_axis) fun n => ?_
  have hm' := S.pow_mem hm n
  rw [axis_pow] at hm'
  exact hm'

end QGCT.Control
