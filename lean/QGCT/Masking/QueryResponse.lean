module

public import QGCT.Masking.QueryProjection

/-!
# An amplified probe with exactly k coherent oracle calls

The readout probability is B² times the usual translated probe
probability. The amplification is certified by the Walsh bound on
the labelled sample list and uses one clean flag.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent.Amplifier

open QGCT.Moments

variable {n m d B : ℕ} {z : Fin m → BitString n} {f : BooleanFunction n}

theorem ray_good (hb : Bounded B f z) (h : BooleanFunction n)
    (a : BitString n) (v : Index m d) (c : Bool) :
    ray n _ (state hb h d d) ((a,(v,false)),c) =
      tone c * (((B:ℝ) * correlation f z h a ^ (d+1) * Probe.amplitude (n+1) m d /
        (m:ℝ)^(d+1) : ℝ):ℂ) := by
  rw [ray_apply,ray_sum]
  simp only [Index,Fintype.card_fun,Fintype.card_fin,Bool.false_eq_true,ite_false,pow_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem ray_norm (hb : Bounded B f z) (h : BooleanFunction n)
    (a : BitString n) (v : Index m d) (c : Bool) :
    ‖ray n _ (state hb h d d) ((a,(v,false)),c)‖ ^ 2 =
      (B:ℝ)^2 * (correlation f z h a ^ (d+1))^2 * (1 / ((2:ℝ)^(n+1)*m^d)) /
        ((m:ℝ)^(d+1))^2 := by
  rw [ray_good,norm_mul,norm_tone,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    mul_pow,mul_pow,Probe.amplitude_sq]

theorem probability (hb : Bounded B f z) (hm : 0 < m) (h : BooleanFunction n) (d : ℕ) :
    prob (ray n _) (state hb h d d) =
      (B:ℝ)^2 * Moments.response (d+1) f z h / ((2:ℝ)^n * m^(2*(d+1))) := by
  let _ : Nonempty (Index m d) := ⟨fun _ => ⟨0,hm⟩⟩
  rw [projection_prob (ray_projection _ _),EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Moments.response,mul_sum,sum_div]
  apply sum_congr rfl
  intro a _
  have hx (v : Index m d) (c : Bool) :
      ray n _ (state hb h d d) ((a,(v,true)),c) = 0 := by simp [ray_apply]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,hx,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add,ray_norm,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Index m d) = m^d by simp [Index],mul_comm 2 (d+1),pow_mul,pow_mul,
    pow_succ 2 n]
  push_cast
  field_simp
  ring

theorem translation (h : BooleanFunction n) (a : BitString n)
    (f : BooleanFunction n) (z : Fin m → BitString n) (k : ℕ) :
    Moments.response k f z (translates h a) = Moments.response k f z h := by
  apply Fintype.sum_equiv (Rigidity.translate a)
  intro x
  simp only [correlation,translates,Rigidity.translate_apply,Noise.shift_assoc]

theorem total_formula (hb : Bounded B f z) (hm : 0 < m) (h : BooleanFunction n) (d : ℕ) :
    total h (start n m d) (unitaries d hb) (ray n _) (d+1) =
      (B:ℝ)^2 * Moments.response (d+1) f z h / (m:ℝ)^(2*(d+1)) := by
  have hh (a : BitString n) := probability hb hm (translates h a) d
  simp only [state,translation] at hh
  rw [total]
  simp only [hh,sum_const,card_univ,rows,nsmul_eq_mul]
  push_cast
  field_simp

end Coherent.Amplifier

end QGCT.Masking
