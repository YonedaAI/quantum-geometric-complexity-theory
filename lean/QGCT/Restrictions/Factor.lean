module

public import QGCT.Restrictions.Signed

/-!
# The response of a Walsh character depends only on degree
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

def degree (w : BitString n) := (univ.filter fun i => w i).card

def placements (n : ℕ) (μ : Law (Axis r)) : Law (Pattern n r) :=
  Law.independent (fun _ => μ)

def pairBit (z z' : BitString r) (b : Bool) (i : Axis r) :=
  if b then sign (readAxis i z) * sign (readAxis i z') else 1

theorem wave_factor (w : BitString n) (a : Pattern n r) (z z' : BitString r) :
    wave w (project a z) * wave w (project a z') =
      ∏ i, pairBit z z' (w i) (a i) := by
  simp only [wave,chi,Int.cast_prod,zs_cast,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases hi : w i <;> simp [pairBit,project,sign]

theorem average_wave (μ : Law (Axis r)) (w : BitString n) (z z' : BitString r) :
    (placements n μ).mean (fun a => wave w (project a z) * wave w (project a z')) =
      kernel μ z z' ^ degree w := by
  simp only [wave_factor,placements]
  rw [Law.expect_prod (fun _ : Fin n => μ) (fun i => pairBit z z' (w i))]
  have he (b : Bool) : μ.mean (pairBit z z' b) = if b then kernel μ z z' else 1 := by
    cases b
    · exact μ.const _
    rfl
  simp only [he,← prod_filter,prod_const,degree]

theorem average_product (μ : Law (Axis r)) (w : BitString n) (g : BooleanFunction r)
    (z z' : BitString r) :
    (placements n μ).mean (fun a =>
      wave w (project a z) * sign (g z) * (wave w (project a z') * sign (g z'))) =
      pairSign g z z' * kernel μ z z' ^ degree w := by
  rw [← average_wave,← Law.scale]
  exact mean_congr _ (fun _ => by unfold pairSign; ring)

theorem average_coeff (μ : Law (Axis r)) (w : BitString n) (g : BooleanFunction r) :
    (placements n μ).mean (fun a => (coeffOn w g a)^2) = response μ (degree w) g := by
  simp only [coeffOn,mean_sq]
  let f (a : Pattern n r) (z : BitString r) := wave w (project a z) * sign (g z)
  rw [Law.comm _ (cube r) (fun a z => (cube r).mean fun y => f a z * f a y)]
  apply mean_congr
  intro z
  rw [Law.comm _ (cube r) (fun a y => f a z * f a y)]
  exact mean_congr _ fun y => average_product μ w g z y

end QGCT.Restrictions
