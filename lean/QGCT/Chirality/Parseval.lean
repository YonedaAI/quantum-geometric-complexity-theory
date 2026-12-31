module

public import QGCT.Chirality.Fourier

/-!
# A dimension-free error estimate for the interpolants
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {d : ℕ}

theorem pulse_conj (j : Fin (d+1)) (m : Fin (period d)) :
    conj (pulse d j m) = (clock j.val : ℂ)^m.val := by
  rw [pulse,weight,← Circle.coe_inv,Circle.coe_inv_eq_conj,map_pow,starRingEnd_self_apply]

theorem duality (a : Fin (d+1) → ℂ) (c : Fin (period d) → ℂ) :
    ∑ m, conj (combine a m) * c m = ∑ i, conj (a i) * evaluate c (clock i.val) := by
  simp only [combine,map_sum,map_mul,pulse_conj,sum_mul,evaluate,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem parseval (a : Fin (d+1) → ℂ) :
    ∑ m, ‖combine a m‖^2 = (∑ i, ‖a i‖^2) * period d := by
  have he := duality a (combine a)
  simp only [interpolate,← mul_assoc,Complex.conj_mul',← sum_mul] at he
  exact_mod_cast he

def energy (a : Fin (d+1) → ℂ) := (∑ i, ‖a i‖^2) * (period d : ℝ)^2

theorem energy_pos {a : Fin (d+1) → ℂ} (ha : a ≠ 0) : 0 < energy a := by
  have hp : 0 < (period d:ℝ) := by exact_mod_cast period_pos _
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  exact mul_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) _⟩) (pow_pos hp _)

theorem envelope (a : Fin (d+1) → ℂ) : (∑ m, ‖combine a m‖)^2 ≤ energy a := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun m => ‖combine a m‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    parseval] at he
  exact he.trans_eq (by unfold energy; ring)

theorem price (a : Fin (d+1) → ℂ) :
    ∑ i : Fin (d+1), ‖evaluate (combine a) (clock i.val)‖^2 = energy a := by
  simp only [interpolate,norm_mul,Complex.norm_natCast,mul_pow,← sum_mul,energy]

end QGCT.Chirality
