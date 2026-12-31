module

public import QGCT.Quantum.SatWeaveWeight

/-!
# Binary packing parameters and gate counts
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

def rowsNeeded (b c : ℕ) := 2^b / b / c + 1

structure Efficient (S : Schema) : Prop where
  large : 64 ≤ S.b
  split : S.b = S.d + (S.a+S.z)
  word : S.c = 2^S.d
  thin : 8*S.c ≤ S.b
  dense : S.b ≤ 16*S.c
  left : S.a ≤ S.b - S.b/2
  right : S.z ≤ S.b - S.b/2
  slots : S.p = rowsNeeded S.b S.c

lemma choose_width (h : 64 ≤ b) :
    ∃ d, d ≤ b ∧ 8*2^d ≤ b ∧ b ≤ 16*2^d := by
  let d := Nat.log 2 b - 3
  have he : 3 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have hd : Nat.log 2 b = d + 3 := (Nat.sub_add_cancel he).symm
  have h₀ := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
  have h₁ := Nat.lt_pow_succ_log_self (b:=2) (by decide) b
  have h₂ := Nat.log_le_self 2 b
  rw [hd,pow_add] at h₀
  rw [hd,pow_succ,pow_add] at h₁
  norm_num at h₀ h₁
  exact ⟨d,by omega,by omega,by omega⟩

lemma choose_schema (h : 64 ≤ b) : ∃ S, S.b = b ∧ Efficient S := by
  obtain ⟨d,hd,h₀,h₁⟩ := choose_width h
  let a := (b-d)/2
  let z := b-d-a
  have he : b = d + (a+z) := by unfold z a;omega
  exact ⟨⟨b,d,a,z,2^d,rowsNeeded b (2^d),layout he rfl⟩,rfl,
    h,he,rfl,h₀,h₁,show a ≤ b-b/2 by unfold a;omega,
    show z ≤ b-b/2 by unfold z a;omega,rfl⟩

lemma cubic_le (h : 32 ≤ n) : (2*n+1)^3 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega

lemma half_saving (hb : 64 ≤ b) (hk : k ≤ b-b/2) :
    b^3 * 2^k ≤ 2^b := by
  have hu : b^3 ≤ 2^(b/2) :=
    (Nat.pow_le_pow_left (show b ≤ 2*(b/2)+1 by omega) _).trans (cubic_le (by omega))
  exact (Nat.mul_le_mul hu (Nat.pow_le_pow_right (by decide) hk)).trans_eq
    (by rw [← pow_add,Nat.add_sub_of_le (by omega : b/2 ≤ b)])

namespace Efficient

variable {S : Schema} (h : Efficient S)
include h

lemma block_fit : 2^S.b / S.b ≤ S.p*S.c := by
  have hc : 0 < S.c := by rw [h.word];positivity
  rw [h.slots,rowsNeeded]
  exact ((Nat.div_lt_iff_lt_mul hc).mp (lt_add_one _)).le

lemma slots_bound : S.b*S.p*S.c ≤ 2^S.b + S.b*S.c := by
  rw [h.slots,rowsNeeded,Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    (Nat.mul_div_le _ _)) le_rfl

lemma b_square : S.b^2 ≤ 2^S.b := by
  have hu := half_saving h.large (show 0 ≤ S.b-S.b/2 from Nat.zero_le _)
  rw [pow_zero,Nat.mul_one] at hu
  exact (Nat.pow_le_pow_right (by have := h.large;omega) (by decide : 2 ≤ 3)).trans hu

lemma step_budget : S.b * (S.b*S.p) ≤ 32 * 2^S.b := by
  have hi : S.b*S.c ≤ 2^S.b :=
    (Nat.mul_le_mul_left _ (show S.c ≤ S.b by have := h.thin;omega)).trans
      (by rw [← sq];exact h.b_square)
  calc
    _ ≤ 16*S.c * (S.b*S.p) := Nat.mul_le_mul_right _ h.dense
    _ = 16*(S.b*S.p*S.c) := by ring
    _ ≤ 16*(2^S.b + S.b*S.c) := Nat.mul_le_mul_left _ h.slots_bound
    _ ≤ _ := by omega

end Efficient

end QGCT.Quantum.SatWeave
