module

public import QGCT.Masking.SubsetTradeoff
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Centered finite differences for scalar moment probes

Use the three-point stencil with coefficients 1, -2, 1. A zero step
annihilates every function. For a nonzero constant step the repeated
difference of an even power will be strictly positive through the
order supported by the exponent.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Stencil

variable {d : ℕ}

def delta : Fin 3 → ℤ := ![-1,0,1]
def weight : Fin 3 → ℤ := ![1,-2,1]

def coefficient (σ : Fin d → Fin 3) : ℤ := ∏ i, weight (σ i)

def offset (v : Fin d → ℤ) (σ : Fin d → Fin 3) : ℤ := ∑ i, delta (σ i) * v i

def apply (v : Fin d → ℤ) (P : ℤ → ℤ) (b : ℤ) : ℤ :=
  ∑ σ, coefficient σ * P (b + offset v σ)

def second (h : ℤ) (P : ℤ → ℤ) (x : ℤ) : ℤ := P (x+h)+P (x-h)-2*P x

theorem apply_zero (v : Fin 0 → ℤ) (P : ℤ → ℤ) (b : ℤ) :
    apply v P b = P b := by simp [apply,coefficient,offset]

theorem split (v : Fin (d+1) → ℤ) (P : ℤ → ℤ) (b : ℤ) :
    apply v P b = apply (fun i => v i.succ) (second (v 0) P) b := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Fin 3)
  rw [apply,← Equiv.sum_comp e (fun σ => coefficient σ * P (b + offset v σ)),
    Fintype.sum_prod_type,sum_comm,apply]
  apply sum_congr rfl
  intro σ _
  have he (x : Fin 3) :
      coefficient (e (x,σ)) * P (b + offset v (e (x,σ))) =
        weight x * coefficient σ *
          P (b + offset (fun i => v i.succ) σ + delta x * v 0) := by
    unfold coefficient offset
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simp [e,add_comm,add_left_comm]
  rw [sum_congr rfl (fun i _ => he i),Fin.sum_univ_three]
  simp [weight,delta,second,sub_eq_add_neg]
  ring

theorem of_zero_step (v : Fin d → ℤ) (hv : ∃ i, v i = 0) (P : ℤ → ℤ) (b : ℤ) :
    apply v P b = 0 := by
  induction d generalizing P with
  | zero => obtain ⟨i,_⟩ := hv; exact Fin.elim0 i
  | succ d ih =>
    rw [split]
    obtain ⟨i,hi⟩ := hv
    cases i using Fin.cases with
    | zero => simp [apply,second,hi,two_mul]
    | succ i => exact ih _ ⟨i,hi⟩ _

theorem apply_sum {I : Type*} (s : Finset I) (v : Fin d → ℤ)
    (c : I → ℤ) (P : I → ℤ → ℤ) (b : ℤ) :
    apply v (fun x => ∑ i ∈ s, c i * P i x) b = ∑ i ∈ s, c i * apply v (P i) b := by
  simp only [apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Positions.Stencil

end QGCT.Masking
