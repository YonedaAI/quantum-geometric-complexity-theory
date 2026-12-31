module

public import QGCT.Masking.QueryEnergyBudget

/-!
# A stronger expansion estimate for sparse quantum gates

Only gates between queries need a support allowance. The last
unitary is absorbed into the effect. The initial support enters as
a square root, and each intermediate column support enters linearly.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Dense.Quadratic

open Cycles (Entry Budget AcceptanceBudget)

variable {I : Type} [Fintype I] {Z : Type} [Fintype Z] {n t q : ℕ} {p : ℕ → ℕ}
    {x : Space n Z} {U : Gates n Z} {E : Experiment n t}

def pull (A : Module.End ℂ (Vector I)) (U : Vector I ≃ₗᵢ[ℂ] Vector I) :=
  U.symm.toLinearEquiv.toLinearMap.comp (A.comp U.toLinearEquiv.toLinearMap)

theorem pull_inner (A : Module.End ℂ (Vector I)) (U : Vector I ≃ₗᵢ[ℂ] Vector I)
    (x y : Vector I) : inner ℂ x (pull A U y) = inner ℂ (U x) (A (U y)) := by
  change inner ℂ x (U.symm (A (U y))) = _
  rw [← U.inner_map_map,U.apply_symm_apply]

theorem pull_rows {A : Module.End ℂ (Vector I)} (hs : A.IsSymmetric)
    (he : IsEffect A) (U : Vector I ≃ₗᵢ[ℂ] Vector I) : rows (pull A U) := by
  apply effect_rows
  · intro x y
    rw [pull_inner]
    change inner ℂ (U.symm (A (U x))) y = _
    rw [← U.inner_map_map,U.apply_symm_apply,hs]
  intro v
  have hh := he (U v)
  rw [U.norm_map] at hh
  simpa only [prob,pull_inner] using hh

def load (t : ℕ) (p : ℕ → ℕ) := (2:ℝ)^t * ∏ j ∈ range t, Real.sqrt (2^p j)

theorem load_step (t : ℕ) (p : ℕ → ℕ) :
    load (t+1) p = 2 * load t p * Real.sqrt (2^p t) := by
  rw [load,load,prod_range_succ,pow_succ]; ring

theorem load_sq (t : ℕ) (p : ℕ → ℕ) :
    load t p ^ 2 = (2:ℝ)^(2*t+∑ j ∈ range t, p j) := by
  simp only [load,mul_pow,← prod_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^p _),
    prod_pow_eq_pow_sum,pow_add,← pow_mul,mul_comm t 2]

def Intervening (U : Gates n Z) (t : ℕ) (p : ℕ → ℕ) :=
  ∀ j < t, ∀ i, Support (U j (EuclideanSpace.basisFun ((BitString n × Z) × Bool) ℂ i)) (p j)

def Sparse (E : Experiment n t) (q : ℕ) (p : ℕ → ℕ) :=
  Support E.x q ∧ Intervening E.U (t-1) p

theorem state (hx : ‖x‖ = 1) (hi : Support x q) (hu : Intervening U t p) :
    Allows t (load t p * Real.sqrt (2^q)) (load t p)
      (fun f => queryRun x U (bitOracle _ f) t) := by
  induction t with
  | zero => simpa [load,queryRun] using Allows.const (n := n) x hx hi
  | succ t ih =>
    have hh := (ih (fun j hj => hu j (by omega))).query.map (hu t (by omega))
    rw [show load (t+1) p * Real.sqrt (2^q) =
      2 * (load t p * Real.sqrt (2^q)) * Real.sqrt (2^p t) by rw [load_step]; ring,load_step]
    exact hh

def amount (t q : ℕ) (p : ℕ → ℕ) :=
  (2:ℝ)^(2*t+∑ j ∈ range (t-1), p j) * Real.sqrt (2^q)

theorem Sparse.bound (h : Sparse E q p) : AcceptanceBudget E (amount t q p) := by
  cases t with
  | zero =>
    simpa only [AcceptanceBudget,Experiment.accept,queryRun,amount,Nat.zero_sub,range_zero,
      sum_empty,Nat.mul_zero,Nat.add_zero,pow_zero,one_mul] using
      (Allows.const (n := n) E.x E.unit h.1).effect (effect_rows E.symm E.effect)
  | succ t =>
    have hh := (state E.unit h.1 h.2).query.effect (pull_rows E.symm E.effect (E.U t))
    change Budget (2*(t+1)) (2*load t p * (2*(load t p * Real.sqrt (2^q))))
      (fun f => (prob (pull E.A (E.U t)) (bitOracle _ f
        (queryRun E.x E.U (bitOracle _ f) t)):ℂ)) at hh
    have hm : 2*load t p * (2*(load t p * Real.sqrt (2^q))) = amount (t+1) q p := by
      rw [amount,Nat.add_sub_cancel,show 2*(t+1)+(∑ j ∈ range t, p j) =
        (2*t+∑ j ∈ range t, p j)+2 by omega,pow_add,← load_sq]
      ring
    rw [hm] at hh
    simpa only [AcceptanceBudget,Experiment.accept,queryRun,prob,pull_inner] using hh

end Coherent.Dense.Quadratic

end QGCT.Masking
