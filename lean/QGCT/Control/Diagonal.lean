module

public import QGCT.Control.Phase

/-!
# Extracting a diagonal axis from one gate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

abbrev BasisChange := unitary Spin

def switch (Q : BasisChange) := Unitary.conjStarAlgAut ℂ Spin Q

theorem switch_special {A : Spin} (Q : BasisChange) (h : Special A) : Special (switch Q A) := by
  rw [switch,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  exact h.change (Unitary.coe_star_mul_self Q)

theorem restore (Q : BasisChange) (A : Spin) : switch (star Q) (switch Q A) = A := by
  rw [switch,switch,Unitary.conjStarAlgAut_star_apply,Unitary.conjStarAlgAut_apply,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul,
    Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one]

theorem switch_continuous (Q : BasisChange) : Continuous (switch Q) := by
  simp only [show ⇑(switch Q) = fun A => Q.val * A * Q.valᴴ from rfl]
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem switch_trace (Q : BasisChange) (A : Spin) : (switch Q A).trace = A.trace := by
  rw [switch,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul]

def skew (A : Spin) := Complex.I • (A - star A)

theorem skew_hermitian (A : Spin) : (skew A).IsHermitian := by
  change star (Complex.I • (A - star A)) = _
  rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,neg_smul,
    ← smul_neg,neg_sub]
  rfl

theorem skew_zero {A : Spin} (h : Special A) (he : skew A 0 1 = 0) : A 0 1 = 0 := by
  rw [h.shape] at he
  simp [skew,frame,Matrix.star_eq_conjTranspose] at he
  exact he

theorem eigenbasis {A : Spin} (h : Special A) :
    ∃ (Q : BasisChange) (z : ℂ), ‖z‖ = 1 ∧ switch Q A = axis z := by
  let G := skew_hermitian A
  let Q : BasisChange := star G.eigenvectorUnitary
  have hd : skew (switch Q A) = diagonal (RCLike.ofReal ∘ G.eigenvalues) := by
    calc
      _ = switch Q (skew A) := by simp only [skew,map_smul,map_sub,map_star]
      _ = _ := G.conjStarAlgAut_star_eigenvectorUnitary
  have hs := switch_special Q h
  have hn := skew_zero hs (by rw [hd,diagonal_apply_ne _ (by decide : (0:Fin 2) ≠ 1)])
  refine ⟨Q,switch Q A 0 0,?_,?_⟩
  · have hh := hs.unit
    rw [hn,norm_zero] at hh
    nlinarith [norm_nonneg (switch Q A 0 0)]
  exact hs.shape.trans (by rw [hn]; rfl)

end QGCT.Control
