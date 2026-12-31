module

public import QGCT.Masking.QueryRoute

/-!
# All amplitudes in the successful flag branch

After the first read the desired empirical correlation has amplitude
multiplier B. The next d queries supply the signed product factors
that yield d more copies of the same correlation upon projection.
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

def state (hb : Bounded B f z) (h : BooleanFunction n) (d r : ℕ) :=
  queryRun (start n m d) (unitaries d hb) (bitOracle _ h) (r+1)

theorem partial_state (hb : Bounded B f z) (h : BooleanFunction n) (a : BitString n)
    (v : Index m d) (r : ℕ) (c : Bool) :
    state hb h d r ((shift (position z r v) a,(v,false)),c) =
      (B:ℂ)/m * (correlation f z h a : ℂ) * (tone c * Probe.amplitude (n+1) m d) *
        ∏ j ∈ range r, tone (f (position z j v)) * tone (h (shift a (position z j v))) := by
  induction r generalizing c with
  | zero =>
    rw [state,queryRun,queryRun,unitaries,LinearIsometryEquiv.trans_apply,move_apply,shift_twice,
      after_one]
    simp [tone,sign]
  | succ r ih =>
    rw [state,queryRun,unitaries,LinearIsometryEquiv.trans_apply,move_apply,shift_twice,move_apply,
      bitOracle_apply,prod_range_succ]
    simp only [state] at ih
    rw [ih,tone_xor,shift_comm (position z r v) a]
    simp only [Function.comp_apply,show tone false = 1 by simp [tone,sign]]
    ring

theorem final_state (hb : Bounded B f z) (h : BooleanFunction n) (a : BitString n)
    (v : Index m d) (c : Bool) :
    state hb h d d ((a,(v,false)),c) =
      (B:ℂ)/m * (correlation f z h a : ℂ) * (tone c * Probe.amplitude (n+1) m d) *
        ((labelled f z).tone h (a,v):ℂ) := by
  have hh := partial_state hb h a v d c
  rw [show position z d v = origin n by simp [position],shift_origin,
    ← Fin.prod_univ_eq_prod_range (fun j =>
      tone (f (position z j v)) * tone (h (shift a (position z j v))))] at hh
  simpa [position,Probe.tone,labelled,tone] using hh

theorem ray_sum (hb : Bounded B f z) (h : BooleanFunction n) (a : BitString n)
    (d : ℕ) (c : Bool) :
    ∑ v, state hb h d d ((a,(v,false)),c) =
      (B:ℂ)/m * ((correlation f z h a : ℂ)^(d+1)) * (tone c * Probe.amplitude (n+1) m d) := by
  simp only [final_state,← mul_sum,← Complex.ofReal_sum,Probe.gain_power]
  have hh : ∑ i, sign ((labelled f z).label i) * sign (h (shift a ((labelled f z).row i))) =
      correlation f z h a := rfl
  rw [hh,Complex.ofReal_pow,pow_succ]
  ring

end Coherent.Amplifier

end QGCT.Masking
