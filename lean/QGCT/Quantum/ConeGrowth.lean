module

public import QGCT.Quantum.ConeScales
import Mathlib.Tactic.Linarith

/-!
# A multiscale growth inequality for arbitrary shared DAGs

For every argument slot p charge d(p) when the parent depends on at
most 2^d(p) times as many raw variables as that argument does. Every
circuit for directed Hamiltonicity must pay order m² log m in these
charges plus the gate count. Bounded local expansion therefore gives
a superlinear lower bound, with no constraint on fanout.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics

namespace QGCT.Quantum.Cone

variable {m n K : ℕ}

lemma slots_le (C : Circuit signature n 1) : Fintype.card C.Slot ≤ 2*C.size := by
  simp only [Circuit.Slot,Fintype.card_sigma,Fintype.card_fin]
  have h (g : Fin C.size) (_ : g ∈ (univ : Finset _)) :=
    Unbranched.arity_le_two (C.program.lines g).op
  simpa only [Fintype.card_fin,sum_const,smul_eq_mul,card_univ,Nat.mul_comm C.size]
    using sum_le_sum h

def Expands (C : Circuit signature n 1) (d : C.Slot → ℕ) : Prop :=
  ∀ p : C.Slot, span C (.gate p.1) ≤ span C (C.slotWire p) * 2^(d p)

variable {C : Circuit signature (m*m) 1}

theorem multiscale (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (d : C.Slot → ℕ) (hd : Expands C d) :
    K*(m*m) ≤ 8 * ∑ p, (d p + 9) := by
  have hl (i : ℕ) (_ : i ∈ range K) :
      (m:ℝ)*m ≤ 8 * ∑ p, charge C (2^(3+i)) p := by
    have hq : 8 ≤ 2^(3+i) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 3 i)
    exact total_charge hm hq hc
  have hsum := sum_le_sum hl
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm (s := range K)] at hsum
  have hslot (p : C.Slot) (_ : p ∈ (univ : Finset _)) :
      (∑ i ∈ range K, charge C (2^(3+i)) p) ≤ (d p:ℝ)+9 := by
    have h := charge_scales C (by omega) hk p (hd p)
    rw [Nat.add_comm K 3,sum_range_add] at h
    have h₀ := sum_nonneg (s := range 3) (fun i _ => charge_nonneg C (2^i) p)
    linarith only [h,h₀]
  have h' := hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum hslot) (by norm_num))
  exact_mod_cast h'

theorem growth_cost (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (d : C.Slot → ℕ) (hd : Expands C d) :
    K*(m*m) ≤ 144*C.size + 8 * ∑ p, d p := by
  have h := multiscale hm hk hc d hd
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
  have := slots_le C
  omega

/-- Bounded expansion of syntactic support. Reuse and scheduling
are unrestricted. -/
theorem bounded_growth (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {d : ℕ} (hd : Expands C (fun _ => d)) :
    K*(m*m) ≤ 16*(d+9)*C.size := by
  have h := multiscale hm hk hc _ hd
  rw [sum_const,card_univ,smul_eq_mul] at h
  linarith only [h,Nat.mul_le_mul_right (d+9) (slots_le C)]

/-- Any prescribed linear coefficient is eventually exceeded for
circuits of bounded local expansion. -/
theorem unbounded_ratio (d r : ℕ) (hm : 2^(16*(d+9)*(r+1)+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hd : Expands C (fun _ => d)) :
    r*(m*m) < C.size := by
  have h₁ : 5 ≤ 16*(d+9)*(r+1)+3 := by
    have := Nat.mul_le_mul (show 9 ≤ d+9 by omega) (show 1 ≤ r+1 by omega)
    linarith only [this]
  have hm' : 20 ≤ m := (le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_right (by decide) h₁)).trans hm
  have h := bounded_growth hm' hm hc hd
  rw [Nat.mul_assoc (16*(d+9))] at h
  have h' := Nat.le_of_mul_le_mul_left h (show 0 < 16*(d+9) by omega)
  have hm₀ : 0 < m := by omega
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hm₀ hm₀)).trans_le h'

end QGCT.Quantum.Cone
