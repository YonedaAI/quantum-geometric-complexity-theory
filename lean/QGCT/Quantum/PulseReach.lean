module

public import QGCT.Quantum.EchoTradeoff

/-!
# Short raw ancestry in directed Boolean DAGs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

def roots (C : Circuit signature n 1) : ℕ → Wire n C.size → Finset (Fin n)
  | _, .input i => {i}
  | 0, .gate _ => ∅
  | t+1, .gate g => univ.biUnion fun j => roots C t ((C.program.lines g).wires j)

@[simp] lemma roots_input (C : Circuit signature n 1) (t : ℕ) (i : Fin n) :
    roots C t (.input i) = {i} := by cases t <;> rfl

lemma root_step (C : Circuit signature n 1) (t : ℕ) (g : Fin C.size)
    (j : Fin (signature.Arity (C.program.lines g).op)) :
    roots C t ((C.program.lines g).wires j) ⊆ roots C (t+1) (.gate g) :=
  fun _ e => mem_biUnion.mpr ⟨j,mem_univ _,e⟩

theorem root_count (C : Circuit signature n 1) (t : ℕ) (w : Wire n C.size) :
    (roots C t w).card ≤ 2^t := by
  induction t generalizing w with
  | zero => cases w <;> simp [roots]
  | succ t ih =>
    cases w with
    | input i => rw [roots_input,card_singleton];exact Nat.pow_pos (by decide)
    | gate g =>
      rw [roots]
      apply card_biUnion_le.trans
      have h := sum_le_sum (s:=univ) fun j _ => ih ((C.program.lines g).wires j)
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
      rw [pow_succ']
      exact h.trans (Nat.mul_le_mul_right _ (Scope.arity C g))

lemma root_mono (C : Circuit signature n 1) (w : Wire n C.size) :
    Monotone (fun t => roots C t w) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing w with
  | zero => cases w <;> simp [roots]
  | succ t ih =>
    cases w with
    | input _ => simp
    | gate g =>
      intro i hi
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
      exact root_step C _ g j (ih _ hj)

def Near (C : Circuit signature n 1) (A : Finset (Fin n)) (t : ℕ) (w : Wire n C.size) :=
  ∃ i ∈ A, i ∈ roots C t w

@[simp] lemma near_input : Near C A t (.input i) ↔ i ∈ A := by simp [Near]

lemma Near.mono (p : Near C A t w) (ht : t ≤ r) : Near C A r w := by
  obtain ⟨i,hi,h⟩ := p
  exact ⟨i,hi,root_mono C w ht h⟩

lemma Near.step {j : Fin (signature.Arity (C.program.lines g).op)}
    (p : Near C A t ((C.program.lines g).wires j)) : Near C A (t+1) (.gate g) := by
  obtain ⟨i,hi,h⟩ := p
  exact ⟨i,hi,root_step C _ g j h⟩

end QGCT.Quantum.Pulse
