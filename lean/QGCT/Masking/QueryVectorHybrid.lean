module

public import QGCT.Masking.QueryVectorLocal

/-!
# One-copy comparisons lift to all joint readouts by replacing one translate at a time
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable (R : Reader I n j (c+1)) (F G : BitString n → BitString j)
    (u : (I → Bool) → ℝ)

def Reader.left (b : Fin c → BitString n) : Reader I n j 1 where
  site := R.site
  read i z := R.read i (Fin.cons (z 0) (fun t => G (shift (b t) (R.site i))))

def Reader.right (a : BitString n) : Reader I n j c where
  site := R.site
  read i z := R.read i (Fin.cons (F (shift a (R.site i))) z)

def Reader.mixed := ∑ a, (R.right F a).observed G u

theorem Reader.mixed_left :
    R.mixed F G u = ∑ b, ∑ a : BitString n, u ((R.left G b).row F (fun _ => a)) := by
  unfold mixed observed
  rw [sum_comm]
  rfl

theorem Reader.diagonal : R.observed F u = R.mixed F F u := by
  let e := Fin.consEquiv (fun _ : Fin (c+1) => BitString n)
  rw [observed,← Equiv.sum_comp e,Fintype.sum_prod_type,mixed]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply congrArg u
  funext i
  apply congrArg (R.read i)
  funext t
  cases t using Fin.cases <;> simp [right,e]

theorem hybrid (δ : ℝ)
    (h : ∀ T : Reader I n j 1,
      |(∑ a : BitString n, u (T.row F (fun _ => a))) -
        (∑ a : BitString n, u (T.row G (fun _ => a)))| ≤ δ * 2^n)
    (R : Reader I n j c) :
    |R.observed F u - R.observed G u| ≤ c*δ*((2:ℝ)^n)^c := by
  induction c with
  | zero =>
    have he (a) : R.row F a = R.row G a := by
      funext i
      exact congrArg (R.read i) (funext fun t => Fin.elim0 t)
    simp [Reader.observed,he]
  | succ c ih =>
    rw [R.diagonal,R.diagonal]
    apply (abs_sub_le _ (R.mixed F G u) _).trans
    have h₁ : |R.mixed F F u - R.mixed F G u| ≤ (2:ℝ)^n*(c*δ*(2^n)^c) := by
      rw [Reader.mixed,Reader.mixed,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply (sum_le_card_nsmul _ _ _ (fun a _ => ih (R.right F a))).trans_eq
      simp [BitString]
    have h₂ : |R.mixed F G u - R.mixed G G u| ≤ ((2:ℝ)^n)^c*(δ*2^n) := by
      rw [R.mixed_left,R.mixed_left,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply (sum_le_card_nsmul _ _ _ (fun b _ => h (R.left G b))).trans_eq
      simp [BitString]
    exact (add_le_add h₁ h₂).trans_eq (by push_cast;ring)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
