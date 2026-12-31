module

public import QGCT.Continuum.Loops
public import QGCT.Ensemble.Anchor

/-!
# The exact finite endpoint quotient and common determinant
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

def diagEnd (z : ℂ) : Spin := !![1,0;0,z]

theorem diagEnd_continuous : Continuous diagEnd := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diagEnd] <;> fun_prop

theorem diagEnd_mul (u v : ℂ) : diagEnd (u*v) = diagEnd u * diagEnd v := by
  simp [diagEnd]

theorem det_B (t : Site) : (B t).det = -1 := by
  have hs : (↑(Real.sqrt (1-t.val^2)):ℂ)^2 = 1-(t.val:ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by nlinarith [t.property.1,t.property.2])]
    simp
  simp [reflect,det_fin_two]
  linear_combination -hs

def evalLeft : Board →* Spin where
  toFun := fun X => X left
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem finiteEnd : programs.map evalLeft = reach tick (reflect 0) := by
  have hh : programs ≤ (reach tick (reflect 0)).comap evalLeft := by
    apply Submonoid.closure_le.mpr
    rintro A (rfl|ha)
    · exact (available _ _).1
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact (available _ _).2
  have hm := Submonoid.map_le_iff_le_comap.mpr hh
  apply le_antisymm hm
  have hc := ((Set.finite_coe_iff.mp Ensemble.finite_zero).subset hm).isClosed
  apply Submonoid.topologicalClosure_minimal _ _ hc
  apply Submonoid.closure_le.mpr
  rintro A (rfl|ha)
  · exact Submonoid.mem_map.mpr ⟨D,motion,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp ha
  exact Submonoid.mem_map.mpr ⟨B,mirror,rfl⟩

variable {X : Board}

theorem left_end (hx : X ∈ closed) : X left ∈ reach tick (reflect 0) := by
  have hc : IsClosed (reach tick (reflect 0) : Set Spin) :=
    Submonoid.isClosed_topologicalClosure _
  have hs : (programs : Set Board) ⊆ {Y | Y left ∈ reach tick (reflect 0)} := by
    intro Y hy
    rw [← finiteEnd]
    exact Submonoid.mem_map.mpr ⟨Y,hy,rfl⟩
  exact closure_minimal hs (hc.preimage (continuous_eval_const left)) hx

def invariants (X : Board) := (∀ t, (X t).det = (X left).det) ∧
    X right = diagEnd (X left).det

theorem restricted (hx : X ∈ closed) : invariants X := by
  let S : Submonoid Board := {
    carrier := {Y | invariants Y}
    one_mem' := ⟨fun _ => rfl,by change (1:Spin) = diagEnd (1:Spin).det; simp [diagEnd,one_fin_two]⟩
    mul_mem' := by
      intro Y W hY hW
      constructor
      · intro t
        change (Y t * W t).det = (Y left * W left).det
        rw [det_mul,det_mul,hY.1 t,hW.1 t]
      change Y right * W right = diagEnd (Y left * W left).det
      rw [hY.2,hW.2,det_mul,diagEnd_mul] }
  have hc : IsClosed (S : Set Board) := by
    have hd (t : Site) : Continuous (fun Y : Board => (Y t).det) :=
      (continuous_eval_const t).matrix_det
    have hi : IsClosed {Y : Board | ∀ t, (Y t).det = (Y left).det} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_eq (hd t) (hd left)
    exact hi.inter (isClosed_eq (continuous_eval_const right) (diagEnd_continuous.comp (hd left)))
  suffices h : closed ≤ S from h hx
  apply Submonoid.topologicalClosure_minimal _ _ hc
  apply Submonoid.closure_le.mpr
  rintro Y (rfl|hy)
  · exact ⟨fun _ => rfl,by simp [tick,det_fin_two,diagEnd]⟩
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨fun t => (det_B t).trans (det_B left).symm,by rw [det_B]; simp [right,reflect,diagEnd]⟩

end QGCT.Continuum
