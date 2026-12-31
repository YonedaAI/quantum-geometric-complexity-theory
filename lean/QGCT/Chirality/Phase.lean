module

public import QGCT.Chirality.Address

/-!
# Nested cyclic clocks wholly inside the positive arc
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

open Real

def angle (j : ℕ) := π/3 * position j
def clock (j : ℕ) := Circle.exp (angle j)
def period (j : ℕ) := 12 * base j

theorem period_pos (j : ℕ) : 0 < period j := Nat.mul_pos (by decide) (base_pos _)

theorem period_le (j : ℕ) : period j ≤ 12 * (j+1) := Nat.mul_le_mul_left _ (scale_bounds j).1

theorem range_angle (j : ℕ) : angle j ∈ Set.Icc (π/3) (2*π/3) := by
  have hp : 0 < π/3 := by positivity
  obtain ⟨hl,hh⟩ := location j
  exact ⟨(lt_mul_of_one_lt_right hp hl).le,(mul_lt_mul_of_pos_left hh hp).le.trans_eq (by ring)⟩

theorem acute {t : ℝ} (h : t ∈ Set.Icc (π/3) (2*π/3)) : 4/5 ≤ sin t := by
  have hb : 4/5 ≤ sin (π/3) := by
    rw [sin_pi_div_three]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  have hn : -(π/2) ≤ π/3 := by linarith [pi_pos]
  rcases le_total t (π/2) with hp|hp
  · exact hb.trans (sin_le_sin_of_le_of_le_pi_div_two hn hp h.1)
  rw [← sin_pi_sub t]
  exact hb.trans (sin_le_sin_of_le_of_le_pi_div_two hn (by linarith) (by linarith [h.2]))

theorem oriented (j : ℕ) : 4/5 ≤ (clock j:ℂ).im := by
  rw [clock,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact acute (range_angle j)

theorem clock_inj : Function.Injective clock := by
  intro i j he
  have hx : (clock i:ℂ).re = (clock j:ℂ).re := by rw [he]
  simp only [clock,Circle.coe_exp,Complex.exp_ofReal_mul_I_re] at hx
  have hh (l : ℕ) : angle l ∈ Set.Icc 0 π :=
    ⟨by linarith [pi_pos,(range_angle l).1],by linarith [pi_pos,(range_angle l).2]⟩
  exact distinct (mul_left_cancel₀ (by positivity : π/3 ≠ 0)
    (strictAntiOn_cos.injOn (hh i) (hh j) hx))

theorem cycle (j : ℕ) : clock j ^ period j = 1 := by
  have hp : (base j:ℝ) ≠ 0 := by exact_mod_cast (base_pos j).ne'
  have he : period j • angle j = tag j • (2*π) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,angle,position,period,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [clock,← Circle.exp_nsmul,he,Circle.exp_nsmul,Circle.exp_two_pi,one_pow]

theorem together {j d : ℕ} (h : j ≤ d) : (clock j:ℂ)^period d = 1 := by
  have hd : period j ∣ period d :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (Nat.log_mono_right (Nat.succ_le_succ h)))
  obtain ⟨a,ha⟩ := hd
  rw [ha,pow_mul,← Circle.coe_pow,cycle,Circle.coe_one,one_pow]

end QGCT.Chirality
