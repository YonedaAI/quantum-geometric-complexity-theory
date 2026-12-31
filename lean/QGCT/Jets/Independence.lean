module

public import QGCT.Jets.Density
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Polynomial independence in the usual algebraic sense
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open MvPolynomial

theorem write (q : MvPolynomial ℕ ℝ) :
    ∃ P : Expr, ∀ v, eval v q = value P v := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨[(c,[])],fun _ => by simp [value]⟩
  | add q r ih ih' =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ih'
    exact ⟨P++Q,fun v => by rw [map_add,hP,hQ,value,value,value,reduce_append]⟩
  | mul_X q r ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨pref r P,fun v => ?_⟩
    rw [map_mul,eval_X,hP,value,value,reduce_pref]
    simp only [product_cons,reduce_mul,mul_comm]

theorem at_point {ι : Type} (v : ℕ → ι → ℝ) (q : MvPolynomial ℕ ℝ) (i : ι) :
    (aeval v q) i = eval (fun j => v j i) q := by
  let f := Pi.evalAlgHom ℝ (fun _ : ι => ℝ) i
  change (f.comp (aeval v)) q = _
  rw [comp_aeval,aeval_eq_eval]
  rfl

variable {p g : ℕ → ℝ}

theorem Law.axis_zero (h : Law p g) (A : Axis) (hp : ∀ k, 0 < p k)
    (hdir : Rich (A.direction g)) (q : MvPolynomial ℕ ℝ)
    (hz : ∀ᶠ m in atTop, eval (snapshot p g A m) q = 0) : q = 0 := by
  obtain ⟨P,hP⟩ := write q
  simp only [hP] at hz
  exact MvPolynomial.funext fun v => by rw [map_zero,hP,h.dense A hp hdir hz]

def heat (p g : ℕ → ℝ) (r m : ℕ) :=
  ∑' j, coeff p g r j * Real.exp (-(g j))^m

def frame (p g : ℕ → ℝ) (m r : ℕ) := heat p g r m

theorem Law.tail_zero (h : Law p g) (hp : ∀ k, 0 < p k) (q : MvPolynomial ℕ ℝ)
    (hz : ∀ᶠ m in atTop, eval (frame p g m) q = 0) : q = 0 :=
  h.axis_zero h.toLadder.axis hp (ordinary_rich h.mono.injective) q hz

theorem Law.independent (h : Law p g) (hp : ∀ k, 0 < p k) :
    AlgebraicIndependent ℝ (heat p g) := by
  rw [algebraicIndependent_iff]
  intro q hq
  apply h.tail_zero hp
  refine Eventually.of_forall fun m => ?_
  exact (at_point (heat p g) q m).symm.trans (congrFun hq m)

end QGCT.Jets
