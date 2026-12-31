module

public import QGCT.Marked.Quadrature
import Mathlib.Tactic.LinearCombination

/-!
# An exceptional horizon at the positive root of x² + x = 1

The four nodes consist of the two signs and two conjugate fifth roots.
They realize three steps, attaining the unrestricted Gram bound with a
finite period. Thus the eventual qualifier in the single-rate theorem matters.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


namespace Golden

def rate := (Real.sqrt 5 - 1) / 2

theorem parameters : 1/3 < rate ∧ rate < 2/3 ∧ rate^2 + rate = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  unfold rate
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem five {a z : ℂ} (ha : a^2+a = 1) (hz : z^2 = a*z-1) :
    z^3 = -a*z-a ∧ z^5 = 1 := by
  have h3 : z^3 = -a*z-a := by
    rw [pow_succ,hz]
    linear_combination a*hz + z*ha
  have h4 : z^4 = a-z := by
    rw [pow_succ,h3]
    linear_combination -a*hz - z*ha
  exact ⟨h3,by rw [pow_succ,h4]; linear_combination -hz⟩

theorem pair {a : ℂ} (ha : a^2+a = 1) :
    ∃ z w : ℂ, z^5 = 1 ∧ w^5 = 1 ∧ z+w = a ∧
      z^2+w^2 = -1-a ∧ z^3+w^3 = -1-a := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-4) (by decide : 0 < (2:ℕ))
  let z := (a+t)/2
  let w := (a-t)/2
  have h0 : z+w = a := by unfold z w; ring
  have hz : z^2 = a*z-1 := by unfold z; linear_combination ht/4
  have hw : w^2 = a*w-1 := by unfold w; linear_combination ht/4
  obtain ⟨hz3,hz5⟩ := five ha hz
  obtain ⟨hw3,hw5⟩ := five ha hw
  refine ⟨z,w,hz5,hw5,h0,?_,?_⟩
  · linear_combination hz + hw + a*h0 + ha
  · linear_combination hz3 + hw3 - a*h0 - ha

theorem measure {a z w : ℂ} (ha : a^2+a = 1) (h1 : z+w = a)
    (h2 : z^2+w^2 = -1-a) (h3 : z^3+w^3 = -1-a) (t : ℕ) (ht : t ≤ 3) :
    let b := (3*a-1)/5
    (1+b)/2 * 1^t + (1-5*b)/2 * (-1)^t + b*z^t + b*w^t = a^t := by
  dsimp only
  interval_cases t
  · ring
  · linear_combination ((3*a-1)/5)*h1 + (3/5)*ha
  · linear_combination ((3*a-1)/5)*h2 - (8/5)*ha
  · linear_combination ((3*a-1)/5)*h3 + (2/5-a)*ha

theorem four : 4 ∈ dimensions (fun t => rate ^ t) 3 := by
  obtain ⟨hl,hr,he⟩ := parameters
  have hc : (rate : ℂ)^2 + rate = 1 := by exact_mod_cast he
  obtain ⟨z,w,hz,hw,h1,h2,h3⟩ := pair hc
  let u := (3*rate-1)/5
  let x : Fin 4 → ℂ := ![1,-1,z,w]
  let p : Fin 4 → ℝ := ![(1+u)/2,(1-5*u)/2,u,u]
  rw [← Fintype.card_fin 4]
  refine quadrature x p (fun i => ?_) (by decide : 0 < (10:ℕ)) (fun i => ?_)
    (by simp) (fun t ht => ?_)
  · fin_cases i <;> simp [p,u] <;> linarith
  · rw [show (10 : ℕ) = 5*2 from rfl,pow_mul]
    fin_cases i <;> norm_num [x,hz,hw]
  · rw [Fin.sum_univ_four]
    simpa [x,p,u] using measure hc h1 h2 h3 t ht

theorem sharp : IsLeast (dimensions (fun t => rate ^ t) 3) 4 := by
  refine ⟨four,?_⟩
  rintro _ ⟨W,hW,hd,U,v,rfl,hv,_⟩
  obtain ⟨hl,hr,_⟩ := parameters
  obtain ⟨p,a,h,ha,hp,he⟩ := one_data (by linarith : 0 ≤ rate) (by linarith)
  rw [← he] at hv
  exact hv.dimension h ha hp (by decide)

end Golden

end QGCT.Marked
