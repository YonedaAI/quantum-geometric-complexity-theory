module

public import QGCT.Cuts.Ceiling
public import QGCT.Masking.QueryMomentEnergy

/-!
# Finite product experiments and random choices of scale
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

variable {α β : Type*} [Fintype α] [Fintype β]

def joint (μ : Law α) (ν : Law β) : Law (α × β) where
  wt p := μ.wt p.1 * ν.wt p.2
  pos _ := mul_nonneg (μ.pos _) (ν.pos _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,ν.total,mul_one,μ.total]

theorem joint_mean (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (joint μ ν).mean f = μ.mean (fun a => ν.mean (fun b => f (a,b))) := by
  simp only [Law.mean,joint,Fintype.sum_prod_type,mul_sum,mul_assoc]

def mixture (μ : Law α) (ν : α → Law β) : Law β where
  wt b := μ.mean fun a => (ν a).wt b
  pos b := μ.nonneg fun a => (ν a).pos b
  total := by
    rw [← μ.sum univ (fun b a => (ν a).wt b)]
    simp [Law.total]

theorem mixture_mean (μ : Law α) (ν : α → Law β) (f : β → ℝ) :
    (mixture μ ν).mean f = μ.mean (fun a => (ν a).mean f) := by
  simp only [Law.mean,mixture,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem scalar (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.mean (fun a => f a * c) = μ.mean f * c := by
  simp only [Law.mean,sum_mul,mul_assoc]

theorem uniform_mean [Nonempty α] (f : α → ℝ) :
    (Law.uniform α).mean f = (∑ a, f a)/(Fintype.card α:ℝ) := by
  simp only [Law.mean,Law.uniform,← mul_sum,div_eq_inv_mul]

theorem mean_sq (μ : Law α) (f : α → ℝ) :
    (μ.mean f)^2 = μ.mean fun a => μ.mean fun b => f a * f b := by
  simp only [Law.scale,scalar,sq]

theorem mean_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    μ.mean f ≤ μ.mean g := μ.mono h

theorem mean_congr (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a = g a) :
    μ.mean f = μ.mean g := congrArg μ.mean (funext h)

def cube (r : ℕ) : Law (BitString r) := Law.uniform _

theorem cube_mean (f : BitString n → ℝ) : (cube n).mean f = (∑ z, f z)/2^n := by
  simp only [cube,uniform_mean,rows,Nat.cast_pow,Nat.cast_ofNat]

end QGCT.Restrictions
