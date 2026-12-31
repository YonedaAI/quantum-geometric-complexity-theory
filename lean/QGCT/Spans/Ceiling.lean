module

public import QGCT.Spans.Balance

/-!
# A square root dependence on the logarithm of the number of input wires
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

theorem balanced_mean (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hp : 0 < k) (hn : 4*n ≤ 2^d) {s : ℝ} (hs : 1 ≤ s) (he : s^2 = d*(k:ℝ)) :
    CheapMean p (5131 * (2^k*s)) := by
  intro S hS
  rcases le_total s (2^k) with h|h
  · obtain ⟨m,hm⟩ := balance_bound hs he h
    exact (uniform_wire p hk hp hn hS m).trans hm
  refine (tiny_span p hk S hS).trans ?_
  rw [doubled_power]
  have hl : 1 ≤ (2:ℝ)^k * s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hs
  linarith only [hl,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^k)]

theorem ceiling (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hp : 0 < k) (hd : 0 < d) (hn : 4*n ≤ 2^d) :
    (p.fee univ).value Set.univ - (p.fee univ).value (inputs n) ≤
      83000 * (k:ℝ) * 2^k * Real.sqrt (d*(k:ℝ)) := by
  let s := Real.sqrt (d*(k:ℝ))
  have he : s^2 = d*(k:ℝ) := Real.sq_sqrt (by positivity)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos hd hp)
  have hh := whole p hk hp (balanced_mean p hk hp hn hs he)
  rw [show (p.fee univ).value Set.univ - (p.fee univ).value (inputs n) = sumTarget p by
    simp only [sumTarget,target,Model.fee,sum_sub_distrib]]
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hp
  have h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hv := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ) * 2^k)
  have ht := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)
  change _ ≤ 83000 * (k:ℝ) * 2^k * s
  linarith only [h₁,hh,hv,ht]

theorem at_inputs (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k) (hp : 0 < k) :
    (p.fee univ).value Set.univ - (p.fee univ).value (inputs n) ≤
      83000 * (k:ℝ) * 2^k * Real.sqrt (((Nat.log 2 n:ℝ)+3)*k) := by
  have hn : 4*n ≤ 2^(Nat.log 2 n + 3) := by
    have h := Nat.mul_le_mul_left 4 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    rw [show Nat.log 2 n+3 = 2+(Nat.log 2 n).succ by omega,pow_add]
    exact h
  simpa only [Nat.cast_add,Nat.cast_ofNat] using ceiling p hk hp (by omega) hn

end QGCT.Spans
