module

public import QGCT.Masking.QueryEnergyRows

/-!
# Simultaneous one-norm and Euclidean expansion bounds

Propagate a nonnegative expansion allowance per amplitude. Control
both the sum and the Euclidean norm of these allowances. At the
final contraction, their product bounds the scalar expansion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Dense.Quadratic

open Cycles (Entry Budget reverse)

variable {I : Type} [Fintype I] {Z : Type} [Fintype Z] {n t p : ℕ} {L D : ℝ}
    {x : BooleanFunction n → Vector I}

def Allows (t : ℕ) (L D : ℝ) (x : BooleanFunction n → Vector I) :=
  0 ≤ D ∧ ∃ w : I → ℝ, ∑ i, w i ≤ L ∧ ∑ i, w i ^ 2 ≤ D ^ 2 ∧
    ∀ i, Budget t (w i) (fun f => x f i)

theorem Allows.const (x : Vector I) (hx : ‖x‖ = 1) (h : Support x p) :
    Allows 0 (Real.sqrt (2^p)) 1 (fun _ : BooleanFunction n => x) :=
  ⟨zero_le_one,fun i => ‖x i‖,Real.le_sqrt_of_sq_le (h.mass hx),
    by rw [← EuclideanSpace.norm_sq_eq,hx],fun _ => Budget.const ..⟩

theorem Allows.map (h : Allows t L D x) {U : Vector I ≃ₗᵢ[ℂ] Vector I}
    (hu : ∀ i, Support (U (EuclideanSpace.basisFun I ℂ i)) p) :
    Allows t (L * Real.sqrt (2^p)) (D * Real.sqrt (2^p)) (fun f => U (x f)) := by
  obtain ⟨hd,w,hw,hq,hb⟩ := h
  let A := U.toLinearEquiv.toLinearMap
  refine ⟨by positivity,push A w,?_,?_,Cycles.linear A hb⟩
  · unfold push
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hb i).nonneg
    exact Real.le_sqrt_of_sq_le ((hu i).mass ((U.norm_map _).trans
      ((EuclideanSpace.basisFun I ℂ).norm_eq_one _)))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (push_energy hu w).trans (mul_le_mul_of_nonneg_right hq (by positivity))

theorem Allows.query {u : BooleanFunction n → Space n Z} (h : Allows t L D u) :
    Allows (t+1) (2*L) (2*D) (fun f => bitOracle _ f (u f)) := by
  obtain ⟨hd,w,hw,hq,hb⟩ := h
  refine ⟨by positivity,fun i => w (reverse i) + w i,?_,?_,?_⟩
  · rw [sum_add_distrib,show ∑ i, w (reverse i) = ∑ i, w i from
      Equiv.sum_comp (Cycles.reverse_inv.toPerm _) _,two_mul]
    exact add_le_add hw hw
  · apply le_trans (b := ∑ i, (2 * (w (reverse i))^2 + 2 * (w i)^2))
    · exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (w (reverse i) - w i)]
    have he : ∑ i, (w (reverse i))^2 = ∑ i, (w i)^2 :=
      Equiv.sum_comp (Cycles.reverse_inv.toPerm _) (fun i => (w i)^2)
    rw [sum_add_distrib,← mul_sum,← mul_sum,he]
    linarith
  rintro ⟨⟨a,z⟩,b⟩
  convert (hb ((a,z),!b)).choose (hb ((a,z),b)) a using 1
  · rfl
  funext f
  cases h : f a <;> simp [h]

theorem Allows.effect (h : Allows t L D x) {A : Module.End ℂ (Vector I)}
    (ha : rows A) :
    Budget (2*t) (D*L) (fun f => (prob A (x f):ℂ)) := by
  obtain ⟨hd,w,hw,hq,hb⟩ := h
  have hh (j) : Budget t D (fun f => A (x f) j) :=
    (Cycles.linear A hb j).weaken (push_le ha hd hq j)
  rw [two_mul]
  apply Budget.real
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply (Budget.sum _ (fun i f => A (x f) i * star (x f i)) (fun i => D*w i)
    (fun i => (hh i).mul (hb i).conj)).weaken
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hw hd

end Coherent.Dense.Quadratic

end QGCT.Masking
