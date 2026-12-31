module

public import QGCT.Quantum.ScatterSymmetry
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A tail estimate for permutations preserving most of a set

The bad event allows a permutation to move up to one eighth of a set
outside it. Sixteen independent samples will suffice for all cuts.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter


variable {n s k t : ℕ}

lemma ratio (hn : 0 < n) (hs : s ≤ n) (hk : k ≤ s) :
    (s.choose k : ℝ) ≤ (s / (n : ℝ)) ^ k * n.choose k := by
  let p := s / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hs)
  have eq : (s : ℝ) = p*n := (div_mul_cancel₀ _ hn'.ne').symm
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ s := by omega
    have h : (↑(s-k) : ℝ) ≤ p*(↑(n-k) : ℝ) := by
      rw [Nat.cast_sub hk',Nat.cast_sub (hk'.trans hs)]
      nlinarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) k)]
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < ↑(k+1) by positivity)
    change _ ≤ p^(k+1) * (n.choose _ : ℝ) * _
    rw [← Nat.cast_mul,Nat.choose_succ_right_eq,mul_assoc,← Nat.cast_mul,
      Nat.choose_succ_right_eq,Nat.cast_mul,Nat.cast_mul,pow_succ]
    exact (mul_le_mul (ih hk') h (by positivity) (by positivity)).trans_eq (by ring)

lemma term (hs : s ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    (n.choose s : ℝ) * p^s ≤ (p+1)^n := by
  rw [add_pow]
  simpa only [one_pow,mul_one,mul_comm] using (single_le_sum
    (s:=range (n+1)) (f:=fun i => p^i * (1:ℝ)^(n-i) * (n.choose i:ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hs)))

lemma choices (hn : 0 < n) (hs : s ≤ n) :
    (n.choose s : ℝ) * (s / (n : ℝ))^s ≤ 4^s := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (term hs (show 0 ≤ s / (n : ℝ) by positivity)).trans
  apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n).trans
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hn'.ne',
    show (s:ℝ) = (s:ℝ)*1 by ring,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) s

lemma discard (ht : 8*t ≤ s) :
    (s.choose t : ℝ)^8 ≤ 2^(5*s) := by
  have h : (s.choose t : ℝ) ≤ (9/8:ℝ)^s * 8^t := by
    have h' := term (n:=s) (s:=t) (by omega) (p:=1/8) (by norm_num)
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h'
    norm_num at h'
    exact h'
  apply (pow_le_pow_left₀ (by positivity) h 8).trans
  calc
    _ = ((9/8:ℝ)^8)^s * 8^(8*t) := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]; ring_nf
    _ ≤ (4:ℝ)^s * 8^s := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by norm_num) s)
      (pow_le_pow_right₀ (by norm_num) ht) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,pow_mul]; norm_num

lemma decay {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ht : 8*t ≤ s) (hk : k = s-t) :
    ((s.choose t:ℝ) * p^k)^8 ≤ p^(2*s) := by
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ (2:ℝ)^(5*s) * p^(5*s+2*s) := mul_le_mul (discard ht)
      (pow_le_pow_of_le_one hp (by linarith) (by omega)) (by positivity) (by positivity)
    _ = (2*p)^(5*s) * p^(2*s) := by rw [mul_pow,pow_add,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (by linarith))

end QGCT.Quantum.Scatter
