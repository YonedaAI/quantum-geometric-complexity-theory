module

public import QGCT.Masking.QueryPromiseTest
public import QGCT.Masking.QueryBitJoint

/-!
# One-sided bounded error against every low table

The promise fixes all translates of one target as the negative side.
The positive side consists of every low table for one fixed list.
Raising the probe order by a constant factor drives the whole low
class into a common small-probability regime.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments

namespace Coherent.Binary

open Amplifier

variable {n m t q B : ℕ} {u g : BooleanFunction n} {z : Fin m → BitString n}

theorem response_power (u g : BooleanFunction n) (z : Fin m → BitString n) (t k : ℕ) :
    Moments.response (t*(k+1)) u z g ≤ Moments.response t u z g ^ (k+1) := by
  let v (a : BitString n) := correlation u z g a ^ (2*t)
  have hv (a) : 0 ≤ v a := (even_two_mul t).pow_nonneg _
  unfold Moments.response
  rw [← mul_assoc,pow_succ',sum_mul]
  apply sum_le_sum
  intro a ha
  rw [pow_mul,pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv _)
    (single_le_sum (f := v) (fun i _ => hv i) ha) k) (hv _)

theorem power_eight (h : (labelled u z).Below g t) :
    256 * Moments.response (t*8) u z g ≤ (m:ℝ)^(2*(t*8)) := by
  rw [Probe.Below,labelled_gain] at h
  have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (response_nonneg (k := t) u z g)) h.le 8
  rw [mul_pow,show (2:ℝ)^8 = 256 by norm_num,← pow_mul,mul_assoc] at hp
  exact (mul_le_mul_of_nonneg_left (response_power u g z t 7) (by norm_num : (0:ℝ) ≤ 256)).trans hp

def Promise (u : BooleanFunction n) (D : Probe n m) (t : ℕ) (E : Experiment n q) : Prop :=
  (∀ a, E.accept (translates u a) = 0) ∧
    ∀ g, D.Below g t → ∀ a, 3/4 ≤ E.accept (translates g a)

theorem promise_upper (hb : Bounded B u z) (hm : 0 < m) (ht : 0 < t) (hB : 0 < B) :
    ∃ q : ℕ, q^2 * B^2 ≤ 1024*t^2*2^n ∧ ∃ A : Experiment n q,
      Promise u (labelled u z) t A := by
  have hr : Reads (fun n m B t D g => (B:ℝ)^2 * D.gain g t / ((2:ℝ)^n*m^(2*t))) :=
    fun _ _ _ _ _ => rfl
  obtain ⟨E,hE,hf⟩ := hr.experiment hm (by positivity : 0 < t*8) hb
  have he (g) : E.accept g =
      (B:ℝ)^2 * Moments.response (t*8) u z g / ((2:ℝ)^n*m^(2*(t*8))) :=
    (hf g).trans (hr.labelled _ _ _ _ _ hm)
  have hu : (B:ℝ)^2 ≤ 2^n * E.accept u := by
    rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (response_self (k := t*8) u z)
      (by positivity : (0:ℝ) ≤ 2^n * (B:ℝ)^2)
    linarith only [hh]
  have hp : 0 < E.accept u :=
    pos_of_mul_pos_right ((by positivity : 0 < (B:ℝ)^2).trans_le hu) (by positivity)
  obtain ⟨q,hq,A,ha,hg⟩ := hE.promise hp
  refine ⟨q,?_,A,ha,fun g hl => hg g ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hu (sq_nonneg (q:ℝ))
    have hi := mul_le_mul_of_nonneg_right hq (by positivity : (0:ℝ) ≤ 2^n)
    push_cast at hi
    exact_mod_cast (show (q:ℝ)^2 * B^2 ≤ 1024*t^2*2^n by linarith only [hh,hi])
  rw [he,he,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((power_eight hl).trans (response_self u z)) (by positivity)

end Coherent.Binary

end QGCT.Masking
