module

public import QGCT.Masking.QueryPairsRecovery

/-!
# All cycle counts via lists of translates

XOR of the translated tables has parity features equal to the
product of their parity features. Two tuples differing in just one
translation encode a prescribed binary difference, independently
of the parity of the cycle count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Cycles

open Witness Fingerprint PlaceGram
open Pairs (translated_gate translated_price)

variable {n c : ℕ}

def row (x : BooleanFunction n) : (c : ℕ) → (Fin c → BitString n) → BooleanFunction n
  | 0, _ => fun _ => false
  | c+1, a => Noise.combine (translates x (a 0)) (row x c (fun i => a i.succ))

theorem row_parity (x : BooleanFunction n) (a : Fin c → BitString n) (S : Finset (BitString n)) :
    character (row x c a) S = ∏ i, character (translates x (a i)) S := by
  induction c with
  | zero => simp [row,character,QGCT.Langlands.Arithmetic.walsh,phaseSign]
  | succ c ih =>
    rw [Fin.prod_univ_succ,← ih]
    simp only [row,character,QGCT.Langlands.Arithmetic.walsh,Noise.combine,phaseSign_xor,
      prod_mul_distrib]

theorem row_bounds {s : ℕ} (x : BooleanFunction n) (a : Fin c → BitString n) :
    (size x ≤ s → size (row x c a) ≤ 1+c*(n+s+4)) ∧
    (Pairs.score x ≤ s → Pairs.score (row x c a) ≤ 1+c*((n:ℝ)+s+4)) := by
  induction c with
  | zero =>
    have he : size (row x 0 a) ≤ 1 := (Synthesis.const (s := inputs n) false).complexity_le
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨fun _ => he,fun _ => (Voting.maximum_complexity _).trans (by exact_mod_cast he)⟩
  | succ c ih =>
    obtain ⟨ih₁,ih₂⟩ := ih (fun i => a i.succ)
    rw [row,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    constructor
    · intro h
      apply (Boolean.complexity_xor_le _ _).trans
      apply (Nat.add_le_add_right (Nat.add_le_add (translated_gate x _) (ih₁ h)) _).trans
      omega
    intro h
    apply (Noise.combine_price _ _).trans
    apply (add_le_add_left (add_le_add (translated_price x _) (ih₂ h)) _).trans
    linarith only [h]

theorem row_axis (x : BooleanFunction n) (hc : 0 < c) (i : Fin n) :
    ∃ a b : Fin c → BitString n, Pairs.axis x i = Noise.combine (row x c a) (row x c b) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let tail := fun _ : Fin l => origin n
  refine ⟨Fin.cons (origin n) tail,Fin.cons (Noise.oneBit i) tail,?_⟩
  funext y
  simp [Pairs.axis,Noise.diff,Noise.combine,row,translates,Bool.xor_comm,Bool.xor_left_comm]

end Coherent.Cycles

end QGCT.Masking
