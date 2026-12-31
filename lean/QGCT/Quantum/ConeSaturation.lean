module

public import QGCT.Quantum.ConePotential
import Mathlib.Tactic.Linarith

/-!
# Many large single-use cones are necessary for linear size

Count the final readout as a use. In a circuit without dead gates the
positive terms of the logarithmic potential occur only at binary gates
used once. For every fixed linear size budget, a constant fraction of
all input positions must be matched in number by such gates whose
supports exceed a growing power of two.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Unbranched

namespace QGCT.Quantum.Cone

variable {n m t K r : ℕ} {C : Circuit signature n 1}

def large (C : Circuit signature n 1) (t : ℕ) : Finset (Fin C.size) :=
  univ.filter fun g => arity C g = 2 ∧ uses C (.gate g) = 1 ∧ 2^t < (inputs C (.gate g)).card

lemma credit_bound (hC : C.NoDeadGates) (hn : 1 ≤ n) (t : ℕ) :
    (∑ g, credit C g) ≤ t*C.size + Nat.log 2 n * (large C t).card := by
  have he (g : Fin C.size) (_ : g ∈ (univ : Finset _)) :
      credit C g ≤ t + if g ∈ large C t then Nat.log 2 n else 0 := by
    have h₁ := gate_used hC g
    have h₂ : arity C g ≤ 2 := arity_le_two _
    by_cases hu : arity C g ≤ uses C (.gate g)
    · simp only [credit,Nat.sub_eq_zero_of_le hu,zero_mul,Nat.zero_le]
    have ha : arity C g = 2 := by omega
    have hb : uses C (.gate g) = 1 := by omega
    rw [credit,ha,hb,show 2-1 = (1:ℕ) by decide,one_mul]
    by_cases h : g ∈ large C t
    · rw [ite_eq_left h]
      exact (level_le C hn _).trans (Nat.le_add_left _ _)
    rw [ite_eq_right h,add_zero]
    have hcard : (inputs C (.gate g)).card ≤ 2^t :=
      le_of_not_gt (fun h' => h (mem_filter.mpr ⟨mem_univ _,ha,hb,h'⟩))
    have hs : span C (.gate g) ≤ 2^t := max_le (Nat.succ_le_of_lt (by positivity)) hcard
    exact (Nat.log_mono_right hs).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,Fintype.card_fin,
    Nat.mul_comm C.size,Nat.mul_comm (large C t).card]

variable {C : Circuit signature (m*m) 1}

theorem saturation (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m) (t : ℕ) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    K*(m*m) + 8*(∑ g, penalty C g) ≤
      (160+8*t)*C.size + 8*Nat.log 2 (m*m)*((large C t).card+1) := by
  have hpos : 1 ≤ m*m := Nat.mul_pos (by omega) (by omega)
  linarith only [growth_potential hm hk hc,credit_bound hn hpos t,level_le C hpos (C.outputs 0)]

/-- With a fixed linear budget r, any t up to about log₂(m)/(16r)
minus 20 forces at least m²/80−1 singly used binary gates on more
than 2^t distinct matrix coordinates each. -/
theorem many_large (hm : 64 ≤ m) (ht : (320+16*t)*r + 3 ≤ Nat.log 2 m)
    (hn : C.NoDeadGates) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hs : C.size ≤ r*(m*m)) :
    m*m ≤ 80*((large C t).card+1) := by
  let K := Nat.log 2 m - 3
  have h₀ : 6 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  have hk : K+3 = Nat.log 2 m := Nat.sub_add_cancel (by omega)
  have hpow : 2^(K+3) ≤ m := by rw [hk]; exact Nat.pow_log_le_self _ (by omega)
  have hlog : Nat.log 2 (m*m) ≤ 5*K := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have h' : m*m < 2^((Nat.log 2 m+1)+(Nat.log 2 m+1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h h
    have hn : 0 < m*m := Nat.mul_pos (by omega) (by omega)
    have := Nat.log_lt_of_lt_pow hn.ne' h'
    omega
  have hmul : (320+16*t)*r ≤ K := by omega
  have hspend : 2*((160+8*t)*C.size) ≤ K*(m*m) := by
    linarith only [Nat.mul_le_mul_left (320+16*t) hs,Nat.mul_le_mul_right (m*m) hmul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
  linarith only [saturation (by omega) hpow t hn hc,hspend,
    Nat.mul_le_mul_right ((large C t).card+1) hlog,Nat.zero_le (∑ g, penalty C g)]

end QGCT.Quantum.Cone
