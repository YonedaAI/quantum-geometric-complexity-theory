module

public import QGCT.Periodic.Forced
public import Mathlib.NumberTheory.Chebyshev

/-!
# Minimum period and exponential cost in the observation horizon
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

theorem period_eq (L : ℕ) : period L = Nat.lcmUpto L := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i hi => ?_
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩)
  · refine Finset.lcm_dvd fun i hi => ?_
    exact dvd_period (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

theorem period_log (L : ℕ) : Real.log (period L) = Chebyshev.psi L := by
  rw [period_eq,Chebyshev.psi_eq_log_lcmUpto]

theorem exponential {L : ℕ} (h : 7 ≤ L) : 2 ^ L ≤ period L := by
  rw [period_eq]
  exact Chebyshev.two_pow_le_lcmUpto h

variable {A : Type*} [Fintype A] {x : A → ℕ} {n L : ℕ}

def Fits {W : Type*} [Fintype W] [DecidableEq W] (x : A → ℕ) (L : ℕ)
    (U : Matrix W W ℂ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ L → (U ^ d).trace = ∑ a, (x a : ℂ) ^ d

theorem grows (hx : ∃ i, 1 < x i) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (∑ i, x i ^ a) < ∑ i, x i ^ b := by
  obtain ⟨i,hi⟩ := hx
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,pow_lt_pow_right₀ hi hab⟩
  rcases Nat.eq_zero_or_pos (x j) with he|hp
  · rw [he,zero_pow ha.ne']
    exact Nat.zero_le _
  exact Nat.pow_le_pow_right hp hab.le

theorem Fits.divides {W : Type*} [Fintype W] [DecidableEq W] {U : Matrix W W ℂ}
    (h : Fits x L U) (hx : ∃ i, 1 < x i) (hn : n ≠ 0) (hu : U ^ n = 1) :
    period L ∣ n := by
  apply forced (v := fun d => ((∑ i, x i ^ d : ℕ) : ℚ)) _ hn hu
  · intro d hd hl
    rw [h d hd hl]
    push_cast
    rfl
  · intro a b ha hb _
    exact_mod_cast (grows hx ha hb).ne

theorem Fits.size {W : Type*} [Fintype W] [DecidableEq W] {U : Matrix W W ℂ}
    (h : Fits x L U) (hn : n ≠ 0) (hu : U ^ n = 1) (hL : 0 < L) :
    (∑ i, x i ^ L) ≤ Fintype.card W := by
  have hd := dimension hn hu L
  have he : (U ^ L).trace = ((∑ i, x i ^ L : ℕ) : ℂ) := by
    rw [h L hL le_rfl]
    push_cast
    rfl
  rw [he,Complex.norm_natCast] at hd
  exact_mod_cast hd

variable [DecidableEq A]

theorem exact_order (hx : ∃ i, 1 < x i) (L : ℕ) :
    orderOf (operator x L) = period L := by
  have hd := orderOf_dvd_of_pow_eq_one (finite_order x L)
  have hn : orderOf (operator x L) ≠ 0 := ne_zero_of_dvd_ne_zero (period_pos L).ne' hd
  have h : Fits x L (operator x L).val := by
    intro d hd' hl
    rw [← Units.val_pow_eq_pow_val]
    exact power_trace x L hd' hl
  refine Nat.dvd_antisymm hd (h.divides hx hn ?_)
  rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]

theorem achievable (hx : ∃ i, 1 < x i) (hn : n ≠ 0) :
    (∃ r : ℕ, ∃ U : GL (Fin r) ℂ, Fits x L U.val ∧ U ^ n = 1) ↔ period L ∣ n := by
  constructor
  · rintro ⟨r,U,h,hu⟩
    exact h.divides hx hn (by rw [← Units.val_pow_eq_pow_val,hu,Units.val_one])
  · intro hd
    let e := Fintype.equivFin (Space x L)
    let f := Matrix.reindexAlgEquiv ℂ ℂ e
    refine ⟨_,Units.map f.toMonoidHom (operator x L),?_,?_⟩
    · intro d hp hl
      change (f (operator x L).val ^ d).trace = _
      rw [← map_pow,← Units.val_pow_eq_pow_val]
      exact (Equiv.sum_comp e.symm (fun i => (operator x L ^ d).val i i)).trans
        (power_trace x L hp hl)
    · rw [← map_pow,orderOf_dvd_iff_pow_eq_one.mp (by rwa [exact_order hx] :
        orderOf (operator x L) ∣ n),map_one]

end QGCT.Periodic
