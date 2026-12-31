module

public import QGCT.Quantum.SurplusCharge

/-!
# Removing a bounded neighborhood of an exceptional gate set
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
    {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}

def Sole (C : Circuit signature n 1) (g h : Fin C.size) :=
  ∀ k, Wire.gate g ∈ args C k → k = h

structure OpenGate (A : Finset (Gain C E)) (g : Fin C.size) : Prop where
  binary : Binary C g
  out : C.outputs 0 ≠ .gate g
  outside : g ∉ spent A


def Safe (A : Finset (Gain C E)) : ℕ → Wire n C.size → Prop
  | 0, _ => True
  | d+1, w => ∀ g, w ∈ args C g → OpenGate A g ∧ Safe A d (.gate g)

lemma Safe.gate (h : Safe A (d+1) w) (e : w ∈ args C g) : OpenGate A g := (h g e).1
lemma Safe.tail (h : Safe A (d+1) w) (e : w ∈ args C g) : Safe A d (.gate g) := (h g e).2

lemma OpenGate.next (h : OpenGate A g) (hn : Normal C) :
    ∃ k, Wire.gate g ∈ args C k := hn.successor _ h.binary.pos h.out

def obstacle (A : Finset (Gain C E)) : Finset (Fin C.size) :=
  univ.filter (fun g => signature.Arity (C.program.lines g).op < 2) ∪
    univ.filter (fun g => C.outputs 0 = .gate g) ∪ spent A

private lemma clear_of_avoid (hg : g ∉ obstacle A) : OpenGate A g := by
  simp only [obstacle,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hg
  exact ⟨hg.1.1,hg.1.2,hg.2⟩

private lemma obstacle_count {G : Circuit signature (m*m) 1} {F : Finset (Fin (m*m))}
    {B : Finset (Gain G F)} (h : Pack B) :
    (obstacle B).card ≤ (Bridge.unary G).card+1+7*B.card := by
  let T := univ.filter (fun g => G.outputs 0 = .gate g)
  have ht : T.card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    Wire.gate.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  change (Bridge.unary G ∪ T ∪ spent B).card ≤ _
  have := card_union_le (Bridge.unary G) T
  have := card_union_le (Bridge.unary G ∪ T) (spent B)
  have := h.bounds
  omega

def sources (C : Circuit signature n 1) : Wire n C.size → Finset (Wire n C.size)
  | .input _ => ∅
  | .gate g => args C g

private lemma source_card (w : Wire n C.size) : (sources C w).card ≤ 2 := by
  cases w with
  | input i => exact Nat.zero_le _
  | gate g => exact card_args C g

def danger (A : Finset (Gain C E)) : ℕ → Finset (Wire n C.size)
  | 0 => ∅
  | d+1 => (obstacle A).biUnion (args C) ∪ (danger A d).biUnion (sources C)

lemma safe (h : w ∉ danger A d) : Safe A d w := by
  induction d generalizing w with
  | zero => exact trivial
  | succ d ih =>
    rw [danger,mem_union,not_or] at h
    exact fun g e => ⟨clear_of_avoid (fun h' => h.1 (mem_biUnion.mpr ⟨g,h',e⟩)),
      ih (fun h' => h.2 (mem_biUnion.mpr ⟨.gate g,h',e⟩))⟩

private lemma danger_size (A : Finset (Gain C E)) (d : ℕ) :
    (danger A d).card + 2*(obstacle A).card ≤ 2^(d+1)*(obstacle A).card := by
  induction d with
  | zero => simp [danger]
  | succ d ih =>
    rw [danger,pow_succ,Nat.mul_right_comm _ 2]
    have ha : ((obstacle A).biUnion (args C)).card ≤ (obstacle A).card*2 :=
      card_biUnion_le.trans ((sum_le_sum fun g _ => card_args C g).trans_eq (by simp))
    have hb : ((danger A d).biUnion (sources C)).card ≤ (danger A d).card*2 :=
      card_biUnion_le.trans ((sum_le_sum fun w _ => source_card w).trans_eq (by simp))
    exact (Nat.add_le_add_right (card_union_le _ _) _).trans (by omega)

theorem danger_bound {G : Circuit signature (m*m) 1} {F : Finset (Fin (m*m))}
    {B : Finset (Gain G F)} (h : Pack B) :
    (danger B 4).card ≤ 30*((Bridge.unary G).card+1+7*B.card) := by
  have ht := danger_size B 4
  have hh := obstacle_count h
  omega

end QGCT.Quantum.Surplus
