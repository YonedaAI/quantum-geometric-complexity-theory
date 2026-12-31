module

public import QGCT.Resolution.Stability

/-!
# A missing spectral arc forces an exponential bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {A : Experiment E} {z : Circle} {K : ℕ}

def Occurs (A : Experiment E) (z : Circle) :=
  ∃ v : E, v ≠ 0 ∧ motion A v = (z:ℂ) • v

theorem Occurs.inv (h : Occurs A z) : Occurs A z⁻¹ := by
  obtain ⟨v,hv,he⟩ := h
  have hx : A.op false v = (z:ℂ)⁻¹ • A.op true v := by
    rw [other he,inv_smul_smul₀ (Circle.coe_ne_zero _)]
  refine ⟨A.op false v,fun he' => hv ((A.op false).injective (he'.trans (map_zero _).symm)),?_⟩
  change A.op false (A.op true (A.op false v)) = (↑z⁻¹:ℂ) • A.op false v
  conv_lhs => rw [hx,map_smul,A.twice,map_smul]
  rfl

def Hits (A : Experiment E) (K : ℕ) (z : Circle) :=
  ∃ t : Circle, Occurs A t ∧ (K:ℝ)*‖(t:ℂ)-z‖ < 4

theorem Hits.inv (h : Hits A K z) : Hits A K z⁻¹ := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t⁻¹,ht.inv,by rwa [Circle.coe_inv_eq_conj,Circle.coe_inv_eq_conj,← map_sub,
    Complex.norm_conj]⟩

theorem decay [FiniteDimensional ℂ E] (hK : 0 < K) (h : ¬Hits A K z) (x : E) (m : ℕ) :
    ‖cascade A z K x m‖^2 ≤ ((1/2:ℝ)^m)^2 * ‖x‖^2 := by
  obtain ⟨n,u,t,hu,he⟩ := frame (motion A)
  rw [← he,← he x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hn : u i = 0
  · simp [hn]
  have ht : 4 ≤ (K:ℝ)*‖(t i:ℂ)-z‖ := le_of_not_gt fun hh =>
    h ⟨_,⟨_,hn,hu i⟩,hh⟩
  rw [passes A z K (hu i),norm_mul,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) (edge _ _ _ hK ht) _) _) (sq_nonneg _)

end QGCT.Resolution
