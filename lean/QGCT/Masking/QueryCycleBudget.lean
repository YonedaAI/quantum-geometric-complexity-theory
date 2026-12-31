module

public import QGCT.Masking.QueryCycleLawThreshold
public import QGCT.Masking.QueryExperiment

/-!
# Absolute coefficient budgets for parity expansions

A budget witnesses a finite expansion in parity characters of
length at most d. Coefficients may be complex. Bounds concern the
sum of their absolute values and allow cancellations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n d m t : ℕ} {a b : ℝ} {u v : BooleanFunction n → ℂ}

inductive Budget (d : ℕ) : ℝ → (BooleanFunction n → ℂ) → Prop
  | term {m : ℕ} (h : m ≤ d) (xs : Fin m → BitString n) (z : ℂ) :
      Budget d ‖z‖ (fun f => z * ∏ i, (sign (f (xs i)):ℂ))
  | add {a b : ℝ} {u v : BooleanFunction n → ℂ} (hu : Budget d a u) (hv : Budget d b v) :
      Budget d (a+b) (fun f => u f + v f)
  | weaken {a b : ℝ} {u : BooleanFunction n → ℂ} (hu : Budget d a u) (h : a ≤ b) : Budget d b u

namespace Budget

theorem nonneg (h : Budget d a u) : 0 ≤ a := by
  induction h with
  | term => exact norm_nonneg _
  | add _ _ hu hv => exact add_nonneg hu hv
  | weaken _ h hu => exact hu.trans h

theorem mono (h : Budget d a u) (ht : d ≤ t) : Budget t a u := by
  induction h with
  | term h xs z => exact .term (h.trans ht) xs z
  | add _ _ hu hv => exact hu.add hv
  | weaken _ h hu => exact hu.weaken h

theorem const (d : ℕ) (z : ℂ) : Budget d ‖z‖ (fun _ : BooleanFunction n => z) := by
  simpa using term (Nat.zero_le d) (fun i => Fin.elim0 i : Fin 0 → BitString n) z

theorem conj (h : Budget d a u) : Budget d a (fun f => star (u f)) := by
  induction h with
  | term h xs z =>
    simpa only [Complex.norm_conj,star_mul',star_prod,Complex.star_def,Complex.conj_ofReal] using
      term h xs (star z)
  | add _ _ hu hv => simp only [star_add]; exact hu.add hv
  | weaken _ h hu => exact hu.weaken h

theorem mul (h : Budget d a u) (g : Budget t b v) :
    Budget (d+t) (a*b) (fun f => u f * v f) := by
  induction h with
  | add _ _ hu hv =>
    simp only [add_mul]
    exact hu.add hv
  | weaken _ h hu => exact hu.weaken (mul_le_mul_of_nonneg_right h g.nonneg)
  | term h xs z =>
    induction g with
    | term hs ys w =>
      have he := term (Nat.add_le_add h hs) (Fin.append xs ys) (z*w)
      simp only [norm_mul,Fin.prod_univ_add,Fin.append_left,Fin.append_right] at he
      convert he using 1
      funext f
      ring
    | add _ _ hu hv =>
      simp only [mul_add]
      exact hu.add hv
    | weaken _ h hu => exact hu.weaken (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem scalar (h : Budget d a u) (z : ℂ) :
    Budget d (a*‖z‖) (fun f => u f * z) := h.mul (const 0 z)

theorem sum {ι : Type*} (S : Finset ι) (u : ι → BooleanFunction n → ℂ) (a : ι → ℝ)
    (h : ∀ i, Budget d (a i) (u i)) :
    Budget d (∑ i ∈ S, a i) (fun f => ∑ i ∈ S, u i f) := by
  induction S using Finset.induction_on with
  | empty => simpa using const (n := n) d 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem indicator (x : BitString n) (e : Bool) :
    Budget 1 1 (fun f => if f x = e then 1 else 0) := by
  let z : ℂ := if e then -(1/2) else 1/2
  have he := (const 1 (1/2)).add (term (show 1 ≤ 1 from le_rfl) (fun _ => x) z)
  have hz : ‖z‖ = 1/2 := by cases e <;> simp [z]
  rw [hz,show ‖(1/2:ℂ)‖ + (1:ℝ)/2 = 1 by norm_num] at he
  convert he using 1
  funext f
  cases e <;> cases h : f x <;> norm_num [z,h,sign]

theorem choose (h : Budget d a u) (g : Budget d b v) (x : BitString n) :
    Budget (d+1) (a+b) (fun f => if f x then u f else v f) := by
  have he := (h.mul (indicator x true)).add (g.mul (indicator x false))
  rw [mul_one,mul_one] at he
  convert he using 1
  funext f
  cases f x <;> simp

end Budget

end Coherent.Cycles

end QGCT.Masking
