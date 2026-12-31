module

public import QGCT.Restrictions.Wave
public import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Random signs separate every input Walsh mode exactly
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

abbrev Tape (n r : ℕ) := Pattern n r × BitString n

def X (a : Tape n r) (z : BitString r) := shift a.2 (project a.1 z)

def corr (f : BooleanFunction n) (g : BooleanFunction r) (a : Tape n r) :=
  (cube r).mean (fun z => sign (f (X a z)) * sign (g z))

def coeffOn (w : BitString n) (g : BooleanFunction r) (a : Pattern n r) :=
  (cube r).mean (fun z => wave w (project a z) * sign (g z))

theorem expansion (f : BooleanFunction n) (g : BooleanFunction r) (a : Pattern n r)
    (σ : BitString n) :
    corr f g (a,σ) = transformSum (fun w => amp f w * coeffOn w g a) σ := by
  have hh (z : BitString r) :
      sign (f (X (a,σ) z))*sign (g z) =
        ∑ w, (amp f w * (wave w (project a z) * sign (g z))) * wave w σ := by
    rw [X,moved,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  unfold corr transformSum coeffOn
  simp only [hh]
  rw [Law.sum (cube r) univ (fun w z =>
    (amp f w * (wave w (project a z) * sign (g z))) * wave w σ)]
  simp only [scalar,Law.scale]

theorem sign_average (f : BooleanFunction n) (g : BooleanFunction r) (a : Pattern n r) :
    (cube n).mean (fun σ => (corr f g (a,σ))^2) =
      (spectrum f).mean (fun w => (coeffOn w g a)^2) := by
  simp only [expansion]
  rw [amplitude]
  simp only [Law.mean,spectrum,mul_pow]

theorem sign_parity {α : Type*} (A : Finset α) (z : α → Bool) :
    sign (parityOn A z) = ∏ i ∈ A, sign (z i) := by
  have hs (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
    cases a <;> cases b <;> norm_num [sign]
  induction A using Finset.induction_on with
  | empty => simp [sign]
  | @insert i A hi ih =>
    rw [parityOn_insert hi,hs,ih,prod_insert hi]

theorem parity_wave (x : BitString n) :
    sign (Cslib.parity n x) = wave (fun _ => true) x := by
  rw [Cslib.parity,sign_parity]
  simp [wave,chi]

theorem parity_corr (g : BooleanFunction r) (a : Pattern n r) (σ : BitString n) :
    (corr (Cslib.parity n) g (a,σ))^2 = (coeffOn (fun _ => true) g a)^2 := by
  simp only [corr,X,parity_wave,wave_shift,mul_assoc,Law.scale]
  rw [mul_pow,wave_sq,one_mul]
  rfl

end QGCT.Restrictions
