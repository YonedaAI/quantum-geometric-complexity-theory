module

public import QGCT.Restrictions.Laws

/-!
# Activating a coordinate on one random latent axis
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

abbrev Axis (r : ℕ) := Option (Fin r)
abbrev Pattern (n r : ℕ) := Fin n → Axis r

def readAxis : Axis r → BooleanFunction r
  | none => fun _ => false
  | some j => fun z => z j

def project (a : Pattern n r) (z : BitString r) : BitString n :=
  fun i => readAxis (a i) z

def onAxes (r : ℕ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) : Law (Axis r) where
  wt j := if j.isSome then t/r else 1-t
  pos j := by split; positivity; linarith
  total := by
    rw [Fintype.sum_option]
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,Option.isSome_some,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by positivity)]
    ring

def kernel (μ : Law (Axis r)) (z z' : BitString r) :=
  μ.mean fun a => sign (readAxis a z) * sign (readAxis a z')

variable {t : ℝ} {z z' : BitString r}

theorem kernel_eq (hr : 0 < r) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (z z' : BitString r) :
    kernel (onAxes r hr ht ht') z z' =
      1-t + t/r * ∑ i, sign (z i)*sign (z' i) := by
  unfold kernel Law.mean
  rw [Fintype.sum_option]
  simp [readAxis,onAxes,← mul_sum,sign_self]

theorem product_bounds (a b : Bool) : -1 ≤ sign a * sign b ∧ sign a * sign b ≤ 1 := by
  cases a <;> cases b <;> norm_num [sign]

theorem signed_corr (z z' : BitString r) :
    -(r:ℝ) ≤ ∑ i, sign (z i)*sign (z' i) ∧ ∑ i, sign (z i)*sign (z' i) ≤ r := by
  constructor
  · simpa using sum_le_sum (s := univ) (fun i _ => (product_bounds (z i) (z' i)).1)
  simpa using sum_le_sum (s := univ) (fun i _ => (product_bounds (z i) (z' i)).2)

theorem signed_off (h : z ≠ z') :
    ∑ i, sign (z i)*sign (z' i) ≤ (r:ℝ) - 2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have he (a b : Bool) (hn : a ≠ b) : sign a*sign b = -1 := by
    cases a <;> cases b <;> norm_num [sign] at *
  have hh : 2 ≤ ∑ i, (1-sign (z i)*sign (z' i)) := by
    have hu := single_le_sum (s := univ) (f := fun i => 1-sign (z i)*sign (z' i))
      (fun i _ => sub_nonneg.mpr (product_bounds _ _).2) (mem_univ j)
    rw [he _ _ hj] at hu
    linarith
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith

end QGCT.Restrictions
