module

public import QGCT.Masking.QueryQuotientLower

/-!
# Sharp order obstruction after reindexing widths

The signed interpolation witness works with arbitrary orders. A
linear lower bound on width converts its counting inequality to the
usual Ω(j/log j) condition on the sequence index.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

open QGCT.Voting

variable {P S : ℕ → ℕ} {U : ℕ → Set ℕ} {L : Tests N}

open Magnitude (extent depth)

def Wide (M : ℕ → ℕ) := ∃ A : ℕ, 0 < A ∧ ∀ᶠ j in atTop, j ≤ M j*A

theorem Wide.growth (h : Wide M) (hp : PolynomiallyBounded P) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ j in atTop, (P j:ℝ) ≤ b^(M j) := by
  obtain ⟨A,hA,ha⟩ := h
  have hb' := zero_le_one.trans hb.le
  filter_upwards [ha,Noise.growth_geometric
    (show PolynomiallyBounded (fun j => P j ^ A) by fun_prop) hb] with j hj hh
  apply le_of_pow_le_pow_left₀ hA.ne' (by positivity)
  rw [← pow_mul]
  rw [Nat.cast_pow] at hh
  exact hh.trans (pow_le_pow_right₀ hb.le hj)

theorem Wide.mono (h : Wide M) (he : ∀ j, M j ≤ N j) : Wide N := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,ha.mono fun j hj => hj.trans (Nat.mul_le_mul_right _ (he j))⟩

theorem extent_bound {A : ℕ} {W : Set ℕ} (ha : 0 < A) (he : n ≤ m*A) :
    2^(n/(extent W n+1)) ≤ (2^(m/(extent W m+1))*2)^A := by
  suffices hh : n/(extent W n+1) ≤ (m/(extent W m+1)+1)*A by
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh
  by_cases hn : n ≤ extent W n
  · rw [Nat.div_eq_of_lt (by omega : n < extent W n+1)]
    exact Nat.zero_le _
  have hu : extent W m ≤ extent W n := by
    rcases Nat.eq_zero_or_pos (extent W m) with hz|hz
    · omega
    obtain ⟨t,ht,hu⟩ := Magnitude.attained hz
    have hh := Magnitude.le_extent (n := n) hu
    omega
  apply Nat.le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hm := Nat.lt_mul_div_succ m (Nat.succ_pos (extent W m))
  have hh := he.trans_lt (Nat.mul_lt_mul_of_pos_right hm ha)
  rw [mul_comm (extent W m+1),mul_right_comm] at hh
  exact hh.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem Restricted.order (h : Restricted M (Reads M U c e)) (hm : PolynomiallyBounded M)
    (hw : Wide M) (he : ∀ᶠ j in atTop, 0 ≤ e j) : Magnitude.Enough U := by
  choose F G hs hg hf using fun j => Magnitude.witness (U j) (M j)
  have hl : Small size G := by
    unfold Small
    exact (show PolynomiallyBounded (fun j => easyBudget (M j)+4)
      by unfold easyBudget; fun_prop).mono_of_le hg
  have hr : ∀ᶠ j in atTop, Reads M U c e j (F j) (G j) := by
    filter_upwards [he] with j hj
    intro d hd xs
    rw [normalized,normalized,hs j d hd xs,sub_self,abs_zero]
    exact hj
  have ho := (log_poly hm (h F G hr hl)).mono_of_le hf
  let t j := extent (U j) (M j)
  have ht : PolynomiallyBounded (fun j => 2^(M j / (t j+1))) :=
    (show PolynomiallyBounded (fun j => (2^((M j-1)/(2*t j+1)))^2 * 4) by
      unfold t; fun_prop).mono_of_le fun j => Magnitude.hidden_le _ _
  obtain ⟨A,hA,ha⟩ := hw
  apply (scale_iff_bigO (depth U)).mp
  apply (show PolynomiallyBounded (fun j => (2^(M j/(t j+1))*2)^A) by fun_prop).mono
  exact ha.mono fun _ hj => extent_bound hA hj

end Coherent.Quotients

end QGCT.Masking
