module

public import QGCT.Quantum.ConeGrowth

/-!
# A support potential that accounts for all repeated uses

The logarithmic growth of every argument slot telescopes exactly.
Every occurrence of a gate as an argument removes one copy of its
potential. A live binary gate used once contributes one copy. Reuse
beyond the arity contributes a penalty on the opposite side.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Unbranched

namespace QGCT.Quantum.Cone

variable {m n K : ℕ} (C : Circuit signature n 1)

def level (w : Wire n C.size) : ℕ := Nat.log 2 (span C w)

def jump (p : C.Slot) : ℕ := level C (.gate p.1) - level C (C.slotWire p)

def arity (g : Fin C.size) := signature.Arity (C.program.lines g).op

def credit (g : Fin C.size) := (arity C g - uses C (.gate g))*level C (.gate g)

def penalty (g : Fin C.size) := (uses C (.gate g) - arity C g)*level C (.gate g)

@[simp] lemma level_input (i : Fin n) : level C (.input i) = 0 := by
  simp [level,span,inputs]

lemma level_mono (p : C.Slot) : level C (C.slotWire p) ≤ level C (.gate p.1) :=
  Nat.log_mono_right (max_le_max le_rfl (card_le_card (inputs_mono C p)))

lemma level_le (hn : 1 ≤ n) (w : Wire n C.size) : level C w ≤ Nat.log 2 n :=
  Nat.log_mono_right (max_le hn ((card_le_univ _).trans_eq (Fintype.card_fin _)))

lemma expands_jump : Expands C (fun p => jump C p + 1) := by
  intro p
  have hu : span C (.gate p.1) ≤ 2^(level C (.gate p.1)+1) :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have hl : 2^level C (C.slotWire p) ≤ span C (C.slotWire p) :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.lt_of_succ_le (le_max_left 1 _)))
  refine hu.trans (le_trans ?_ (Nat.mul_le_mul_right _ hl))
  rw [← pow_add,← add_assoc,jump,Nat.add_sub_of_le (level_mono C p)]

theorem potential :
    (∑ p, jump C p) + (∑ g, penalty C g) =
      (∑ g, credit C g) + level C (C.outputs 0) := by
  have hw := sum_uses C (level C)
  simp only [level_input,mul_zero,sum_const_zero,zero_add] at hw
  have hs : (∑ p : C.Slot, level C (C.slotWire p)) + level C (C.outputs 0) =
      ∑ g, uses C (.gate g) * level C (.gate g) := by
    simpa only [Circuit.Slot,Fintype.sum_sigma] using! hw.symm
  have ht : (∑ p : C.Slot, level C (.gate p.1)) =
      ∑ g, arity C g * level C (.gate g) := by
    simp only [Circuit.Slot,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,arity]
  have hj (p : C.Slot) (_ : p ∈ (univ : Finset _)) :
      jump C p + level C (C.slotWire p) = level C (.gate p.1) :=
    Nat.sub_add_cancel (level_mono C p)
  have hb (g : Fin C.size) (_ : g ∈ (univ : Finset _)) :
      arity C g * level C (.gate g) + penalty C g =
        uses C (.gate g) * level C (.gate g) + credit C g := by
    unfold penalty credit
    rw [← Nat.add_mul,← Nat.add_mul]
    congr 1
    omega
  have h₁ := sum_congr rfl hj
  have h₂ := sum_congr rfl hb
  rw [sum_add_distrib,ht] at h₁
  rw [sum_add_distrib,sum_add_distrib] at h₂
  omega

variable {C : Circuit signature (m*m) 1}

/-- All circuits, with or without dead gates. -/
theorem growth_potential (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    K*(m*m) + 8*(∑ g, penalty C g) ≤
      160*C.size + 8*((∑ g, credit C g) + level C (C.outputs 0)) := by
  have h := growth_cost hm hk hc _ (expands_jump C)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at h
  rw [← potential]
  have := slots_le C
  omega

end QGCT.Quantum.Cone
