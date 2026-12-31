module

public import QGCT.Restrictions.Factor

/-!
# A single random restriction suppresses every balanced test in mean square
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

theorem at_one_scale (μ : Law (Axis r)) (f : BooleanFunction n) (g : BooleanFunction r) :
    (joint (placements n μ) (cube n)).mean (fun a => (corr f g a)^2) =
      (spectrum f).mean fun w => response μ (degree w) g := by
  rw [joint_mean]
  simp only [sign_average]
  rw [Law.comm _ (spectrum f) (fun a w => (coeffOn w g a)^2)]
  exact mean_congr _ fun w => average_coeff μ w g

theorem parity_scale (μ : Law (Axis r)) (g : BooleanFunction r) :
    (joint (placements n μ) (cube n)).mean (fun a => (corr (Cslib.parity n) g a)^2) =
      response μ n g := by
  rw [joint_mean]
  simp only [parity_corr,Law.const,average_coeff]
  simp [degree]

namespace Schedule

variable {L : ℕ} (S : Schedule r L)

def law (n : ℕ) : Law (Tape n r) :=
  mixture S.choice fun i => joint (placements n (S.μ i)) (cube n)

theorem variance (f : BooleanFunction n) {g : BooleanFunction r} (hg : balanced g) :
    (S.law n).mean (fun a => (corr f g a)^2) ≤ 3/L := by
  rw [law,mixture_mean]
  simp only [at_one_scale]
  rw [Law.comm _ (spectrum f) (fun i w => response (S.μ i) (degree w) g)]
  exact Law.le_const _ fun w => S.mean (degree w) hg

theorem parity_variance (hn : S.Fast n) (g : BooleanFunction r) :
    (S.law n).mean (fun a => (corr (Cslib.parity n) g a)^2) ≤ 2/L := by
  rw [law,mixture_mean]
  simp only [parity_scale]
  exact S.fast_mean hn _

end Schedule

end QGCT.Restrictions
