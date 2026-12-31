module

public import QGCT.Quantum.PulseAverage

/-!
# An unconditional logarithmic tradeoff for shared circuits
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m A r h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical

variable {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : Modes m → (Labels m → Bool) → Advice}
    {z : Modes m → (Labels m → Bool) → Fin C.size → Symbol}

def scale (m : ℕ) := Nat.log 8 (m/15488)

private lemma weak_double (r : ℕ) : r+1 ≤ 2^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ];omega

lemma scale_bound (hm : 15488 ≤ m) :
    7744*((scale m+1)*4^(scale m)) ≤ m*m ∧ 88*colors (scale m+1) (scale m)*m ≤ m*m := by
  have he : 15488*((scale m+1)*4^(scale m)) ≤ m := by
    have h₁ := Nat.mul_le_mul_right (4^(scale m)) (weak_double (scale m))
    rw [← mul_pow] at h₁
    rw [mul_comm]
    apply (Nat.le_div_iff_mul_le (by decide)).mp
    exact h₁.trans (Nat.pow_log_le_self 8 (by omega))
  have h₂ : m ≤ m*m := Nat.le_mul_of_pos_left _ (by omega)
  unfold colors
  exact ⟨by omega,Nat.mul_le_mul_right m (by rw [← mul_assoc];exact he)⟩

open Filter

theorem scale_ge (k : ℕ) : ∀ᶠ m in atTop, k ≤ scale m := by
  filter_upwards [eventually_ge_atTop (8^k*15488)] with m hm
  have h : 8^k ≤ m/15488 := (Nat.le_div_iff_mul_le (by decide)).mpr hm
  exact (Nat.le_log_iff_pow_le (by decide) (ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) h))).mpr h

/-- A logarithmic combined price on all shared De Morgan DAGs. The second
summand charges the changes in local symbols averaged across all modes
and all words. It counts each gate once and allows m free shared bits. -/
theorem combined (G : Grid m) (hm : 15488 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hd : ∀ u, Describes ((play G (by omega) u).signals C) (θ u) (z u))
    (he : Fintype.card Advice ≤ 2^m) :
    Fintype.card (Modes m)*(scale m*(m*m*volume (Labels m))) ≤
      Fintype.card (Modes m)*(C.size*volume (Labels m)) + 176*∑ u, ∑ g, influence (z u) g := by
  by_cases hg : C.size ≤ (scale m+1)*(m*m)
  · obtain ⟨hr,hh⟩ := scale_bound hm
    exact (average G (by omega) hc (Nat.succ_pos _) hg hr hd he hh).trans (Nat.le_add_left _ _)
  have hl : scale m*(m*m) ≤ C.size := le_trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)) (le_of_not_ge hg)
  rw [← mul_assoc (scale m)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)) (Nat.le_add_right _ _)

end QGCT.Quantum.Pulse
