module

public import QGCT.Gap.HamiltonBatch
public import Mathlib.Data.Nat.Choose.Cast

/-!
# A quadratic lower bound on unrestricted Hamiltonian prices

The certificate works against arbitrary compare-exchanges and
against every reserve-restoring operation. The ratio to the number
of input entries tends from below to five quarters.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

open Branch Filter

def floorPrice (m : ℕ) : ℝ := (5*(m:ℝ)^2-9*m+2)/4

theorem floor_eq (h : 2 ≤ m) :
    floorPrice m = (↑(m*(m-1)-1:ℕ):ℝ) + ((m-2).choose 2:ℝ)/2 := by
  have hp : 1 ≤ m*(m-1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_choose_two,Nat.cast_sub h]
  unfold floorPrice
  push_cast
  ring

theorem charge_price (h : 2 ≤ m) (N : ℕ) :
    (N:ℝ)*floorPrice m + (N%2:ℕ)*((m-2).choose 2:ℝ)/2 = chargeCount m N := by
  have hh : 2*(↑((N+1)/2:ℕ):ℝ) = N + (↑(N%2:ℕ):ℝ) := by
    exact_mod_cast (show 2*((N+1)/2) = N+N%2 by omega)
  rw [chargeCount,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,floor_eq h]
  linarith only [congrArg (fun t : ℝ => t*((m-2).choose 2:ℝ)) hh]

theorem finite (h : 2 ≤ m) (R N : ℕ) :
    (N:ℝ)*floorPrice m + (N%2:ℕ)*((m-2).choose 2:ℝ)/2 ≤
      reserveCost {directedHamiltonian m} R N := by
  rw [charge_price h]
  exact Nat.cast_le.mpr (reserve_bound h R N)

theorem lower (h : 2 ≤ m) : Lower {directedHamiltonian m} (floorPrice m) := by
  intro N _
  apply le_trans _ (Nat.cast_le.mpr (binary_batch h N))
  rw [← charge_price h]
  exact le_add_of_nonneg_right (by positivity)

theorem price (h : 2 ≤ m) :
    (5*(m:ℝ)^2-9*m+2)/4 ≤ maximumPrice {directedHamiltonian m} := (lower h).price

theorem certified (h : 2 ≤ m) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice (m*m) b,
      (5*m^2+2)*b ≤ 4*p.value {directedHamiltonian m} + 9*m*b := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained {directedHamiltonian m}
  refine ⟨b,hb,p,?_⟩
  have he := price h
  rw [← hp,le_div_iff₀ (Nat.cast_pos.mpr hb)] at he
  have hh : (5*(m:ℝ)^2+2)*b ≤ 4*p.value {directedHamiltonian m} + 9*m*b := by
    linarith only [he]
  exact_mod_cast hh

theorem ordinary (h : 2 ≤ m) :
    3*m^2 + 4 ≤ 2*complexity interpretation (single (directedHamiltonian m)) + 7*m := by
  have he := finite h 0 1
  rw [reserve_zero,singleton_cost_one,floorPrice,Nat.cast_choose_two,Nat.cast_sub h] at he
  norm_num at he
  have hh : 3*(m:ℝ)^2 + 4 ≤
      2*complexity interpretation (single (directedHamiltonian m)) + 7*m := by
    linarith only [he]
  exact_mod_cast hh

theorem ratio {r : ℝ} (hr : r < 5/4) :
    ∀ᶠ m : ℕ in atTop, r ≤ maximumPrice {directedHamiltonian m}/(m:ℝ)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (9/(5-4*r))
  filter_upwards [eventually_ge_atTop (max 2 k)] with m hm
  have h : 2 ≤ m := le_trans (le_max_left _ _) hm
  have h₁ := (div_lt_iff₀ (show 0 < 5-4*r by linarith only [hr])).mp
    (hk.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)))
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (by positivity)]
  linarith only [price h,mul_lt_mul_of_pos_left h₁ hp]

end QGCT.Gap.Slices.Cut.Hamilton
