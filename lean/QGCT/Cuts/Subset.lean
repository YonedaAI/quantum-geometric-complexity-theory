module

public import QGCT.Cuts.Mode

/-!
# Exact Bernoulli probabilities on the observed portion of a pool
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

variable [Fintype X] {R A : Finset X}

def randomSet (f : X → Bool) := univ.filter fun y => f y

omit [DecidableEq X] in
@[simp] theorem mem_randomSet (f : X → Bool) (y : X) : y ∈ randomSet f ↔ f y = true := by
  simp [randomSet]

def coins (X : Type*) [Fintype X] [DecidableEq X] (ν : Law Bool) :=
  Law.independent fun _ : X => ν

theorem bit_prob (ν : Law Bool) (x : X) :
    (coins X ν).prob (fun b => b x = true) = ν.wt true := by
  simpa [coins] using (Law.cylinder (fun _ : X => ν) {x} (fun _ => true))

theorem expected_size (ν : Law Bool) (R : Finset X) :
    (coins X ν).mean (fun b => ((R ∩ randomSet b).card:ℝ)) = R.card * ν.wt true := by
  have he (b : X → Bool) : ((R ∩ randomSet b).card:ℝ) =
      ∑ y ∈ R, if b y = true then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      show R ∩ randomSet b = R.filter (fun y => b y) by ext; simp]
  simp only [he]
  rw [Law.sum (coins X ν) R (fun y b => if b y = true then (1:ℝ) else 0)]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y _
  refine Eq.trans ?_ (bit_prob ν y)
  apply congrArg (coins X ν).mean
  funext b
  by_cases h : b y = true <;> simp [h]

theorem trace_probability (ν : Law Bool) (ha : A ⊆ R) :
    (coins X ν).prob (fun b => R ∩ randomSet b = A) =
      weight (ν.wt true) R.card A.card := by
  have he (b : X → Bool) :
      R ∩ randomSet b = A ↔ ∀ y ∈ R, b y = decide (y ∈ A) := by
    constructor
    · rintro rfl y hy
      simp [hy]
    intro h
    ext y
    by_cases hy : y ∈ R
    · simp [hy,h _ hy]
    simp [hy,show y ∉ A from fun hz => hy (ha hz)]
  rw [Law.pr_congr _ he,coins,Law.cylinder,← prod_sdiff ha]
  have hv := ν.total
  rw [Fintype.sum_bool] at hv
  have hf : ν.wt false = 1 - ν.wt true := by linarith
  have hh : (∏ y ∈ R \ A, ν.wt (decide (y ∈ A))) = (1-ν.wt true)^(R \ A).card :=
    prod_eq_pow_card fun y hy => by simp [(mem_sdiff.mp hy).2,hf]
  have hh' : (∏ y ∈ A, ν.wt (decide (y ∈ A))) = (ν.wt true)^A.card :=
    prod_eq_pow_card fun y hy => by simp [hy]
  rw [hh,hh',card_sdiff_of_subset ha,mul_comm]
  rfl

def trial {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  wt b := if b then p else 1-p
  pos b := by cases b; exact sub_nonneg.mpr hu; exact hp
  total := by simp

end QGCT.Cuts
