module

public import QGCT.Gap.TwoRows

/-!
# A concave charge whose rounded value is a ceiling logarithm

For counts below 2^n the identity charge(2k+1) = charge(k) + 2^n
holds exactly. Each dyadic block of unit increments contributes one
gate budget. This interpolates the Markov decrease thresholds without
rounding the submodular valuation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k r : ℕ}

def weightAt (n i : ℕ) := 2^(n-Nat.log 2 (i+1))

def charge (n k : ℕ) := ∑ i ∈ range k, weightAt n i

@[simp] theorem charge_zero (n : ℕ) : charge n 0 = 0 := by simp [charge]

theorem charge_succ (n k : ℕ) : charge n (k+1) = charge n k + weightAt n k :=
  sum_range_succ _ _

theorem charge_strict (n : ℕ) : StrictMono (charge n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [charge_succ]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem weightAt_anti (n : ℕ) : Antitone (weightAt n) := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_left (Nat.log_mono_right (Nat.succ_le_succ hij)) _)

theorem charge_square {u i a c : ℕ} (n : ℕ) (hi : i ≤ a) (h : a ≤ u) (hc : u+i ≤ a+c) :
    charge n u + charge n i ≤ charge n a + charge n c := by
  let t := u - a
  have hu : u = a+t := by unfold t; omega
  have hv : i+t ≤ c := by unfold t; omega
  have hh : ∑ j ∈ range t, weightAt n (a+j) ≤ ∑ j ∈ range t, weightAt n (i+j) :=
    sum_le_sum fun j _ => weightAt_anti n (Nat.add_le_add_right hi _)
  rw [hu]
  apply le_trans _ (Nat.add_le_add_left ((charge_strict n).monotone hv) _)
  unfold charge
  rw [sum_range_add,sum_range_add]
  omega

theorem weightAt_split (h : k+1 < 2^n) :
    weightAt n (2*k+1) + weightAt n (2*k+2) = weightAt n k := by
  have hu (x : ℕ) (hx : x/2 = k+1) : Nat.log 2 x = Nat.log 2 (k+1) + 1 := by
    have hh := Nat.log_div_base 2 x
    have hl := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ x by omega)
    rw [hx] at hh
    omega
  have he : n - Nat.log 2 (k+1) = n - (Nat.log 2 (k+1)+1) + 1 := by
    have hh : Nat.log 2 (k+1) < n := by
      by_contra! hu
      exact h.not_ge ((Nat.pow_le_pow_right (by decide) hu).trans
        (Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)))
    omega
  unfold weightAt
  rw [hu _ (show (2*k+1+1)/2 = k+1 by omega),
    hu _ (show (2*k+2+1)/2 = k+1 by omega),he,pow_succ]
  omega

theorem charge_double (h : k < 2^n) : charge n (2*k+1) = charge n k + 2^n := by
  induction k with
  | zero => simp [charge,weightAt]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,charge_succ,charge_succ,
      ih (by omega),charge_succ]
    have hh := weightAt_split h
    omega

theorem charge_step {j : ℕ} (ht : j < 2^(n+1)) (h : j ≤ 2*k+1) :
    charge n j ≤ charge n k + 2^n := by
  let m := min k (2^n-1)
  have hp := Nat.two_pow_pos n
  rw [pow_succ] at ht
  apply le_trans _ (Nat.add_le_add_right ((charge_strict n).monotone (show m ≤ k from min_le_left _ _)) _)
  rw [← charge_double (by unfold m; omega)]
  exact (charge_strict n).monotone (by unfold m; omega)

theorem charge_dyadic (h : 2^r - 1 < 2^(n+1)) : charge n (2^r-1) = r*2^n := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp := Nat.two_pow_pos r
    rw [pow_succ 2 r,pow_succ 2 n] at h
    rw [pow_succ 2 r]
    have hl : 2^r-1 < 2^n := by omega
    rw [show 2^r*2-1 = 2*(2^r-1)+1 by omega,charge_double hl,ih (by rw [pow_succ]; omega),Nat.succ_mul]

theorem charge_le_iff (hk : k < 2^(n+1)) (r : ℕ) :
    charge n k ≤ r*2^n ↔ k < 2^r := by
  constructor
  · intro h
    by_contra! hu
    have hp := Nat.two_pow_pos r
    have hh := (charge_strict n (show 2^r-1 < k by omega)).trans_le h
    rw [charge_dyadic (by omega)] at hh
    exact lt_irrefl _ hh
  induction r generalizing k with
  | zero =>
    intro hh
    simp [show k = 0 by simpa using hh]
  | succ r ih =>
    intro hh
    rw [pow_succ] at hh
    have hu := ih (k := k/2) (by omega) (by omega)
    rw [Nat.succ_mul]
    exact (charge_step hk (show k ≤ 2*(k/2)+1 by omega)).trans (Nat.add_le_add_right hu _)

theorem charge_ceil (hk : k < 2^(n+1)) :
    ⌈(charge n k : ℚ) / (2^n : ℕ)⌉₊ = Nat.clog 2 (k+1) := by
  apply eq_of_forall_ge_iff
  intro r
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos n)),
    Nat.clog_le_iff_le_pow (by decide)]
  exact_mod_cast charge_le_iff hk r

end QGCT.Gap.Slices
