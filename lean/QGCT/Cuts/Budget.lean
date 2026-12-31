module

public import QGCT.Cuts.Average

/-!
# A global charge bound at each size of the settled region
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {I : Type*} [Fintype I] {i t : ℕ} {C : ℝ}

def allowance (C : ℝ) (k i t : ℕ) :=
  (t:ℝ)^2 * (1 + 2^(t+1) * (tries i:ℝ)) + 100 * (C * 2^(k+t) * 18)

theorem bill_budget (ν : Law Bool) (hC : Gain C) (k i t : ℕ) (p : Model n I) :
    ∑ j, bill ν C k i t (p.row j) ≤ allowance C k i t := by
  unfold bill
  rw [← Law.sum (coins (BitString n) ν) univ (fun j b => costStep C k i t (p.row j) (randomSet b))]
  apply Law.le_const
  intro b
  simp only [costStep,sum_add_distrib,← mul_sum]
  unfold allowance
  have hc := hC.pos
  have h₁ := entry_budget p (randomSet b)
  have h₂ := refill_budget p i (randomSet b)
  have h₃ := energy_budget p (randomSet b)
  gcongr

def price (p : Model n I) (R : I → Finset (BitString n)) (i : ℕ) :=
  ∑ j, level (p.row j) (R j) i

theorem stage (hC : Gain C) (p : Model n I) (R : I → Finset (BitString n))
    (hr : ∀ j, (p.row j).points ⊆ R j) (hk : ∀ j, (R j).card = k)
    (hi : i < k) (ht : k-i = t) :
    (t:ℝ)^2 * (price p R (i+1) - price p R i) ≤
      (4*i+2:ℝ) * allowance C k i t := by
  obtain ⟨ν,hu,he⟩ := choose_trial hi
  have hm := modes ν hu (R := (univ : Finset (Fin k)))
    (by rw [card_univ,Fintype.card_fin]) he hi
  have hh := (sum_le_sum (s := univ)
    (fun j _ => mean_step ν hC (hr j) (hk j) hi ht)).trans (bill_budget ν hC k i t p)
  rw [← mul_sum,← mul_sum,sum_sub_distrib] at hh
  let z := (t:ℝ)^2 * (price p R (i+1) - price p R i)
  change z ≤ _
  by_cases hz : 0 ≤ z
  · refine (le_mul_of_one_le_left hz hm).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hc := hC.pos
  exact (le_of_not_ge hz).trans (by unfold allowance; positivity)

end QGCT.Cuts
