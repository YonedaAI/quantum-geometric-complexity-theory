module

public import QGCT.Quantum.SurplusAbsorb

/-!
# Disjoint local savings on one or two inputs

A gain consists of four gates for one pinned variable, or seven
for two. Each paid gate is either dead or has a fixed argument.
Every consumer of a dead gate must itself have a fixed value.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {i j : Fin n} {b c : Bool} {g : Fin C.size} {w : Wire n C.size}

def Fixed (C : Circuit signature n 1) (i j : Fin n) (b : Bool)
    (w : Wire n C.size) (c : Bool) :=
  ∀ x : BitString n, x i = b → x j = b → traceAt C x w = c

def Saved (C : Circuit signature n 1) (i j : Fin n) (b : Bool) (g : Fin C.size) :=
  ∃ w ∈ args C g, ∃ c, Fixed C i j b w c

lemma Fixed.saved (h : Fixed C i j b w c) (hw : w ∈ args C g) : Saved C i j b g :=
  ⟨w,hw,c,h⟩

lemma Fixed.first (C : Circuit signature n 1) (i j : Fin n) (b : Bool) :
    Fixed C i j b (.input i) b := fun _ h _ => h

lemma Fixed.second (C : Circuit signature n 1) (i j : Fin n) (b : Bool) :
    Fixed C i j b (.input j) b := fun _ _ h => h

lemma Fixed.force (h : Fixed C i j b w c) (hg : Binary C g)
    (hw : w ∈ args C g) (hc : c = bit C g) : Fixed C i j b (.gate g) c := by
  intro x hi hj
  rw [trace_gate,hg.force hw _ ((h x hi hj).trans hc),hc]

lemma Fixed.both {u : Wire n C.size} (h : Fixed C i j b w c)
    (h' : Fixed C i j b u c) (hg : Pair C g w u) : Fixed C i j b (.gate g) c := by
  intro x hi hj
  rw [hg.eval,h x hi hj,h' x hi hj,logic_same]

structure Gain (C : Circuit signature n 1) (E : Finset (Fin n)) where
  i : Fin n
  j : Fin n
  b : Bool
  paid : Finset (Fin C.size)
  dead : Finset (Fin C.size)
  left : i ∈ E
  right : j ∈ E
  count : paid.card = 3*({i,j} : Finset (Fin n)).card+1
  out : ∀ g ∈ dead, C.outputs 0 ≠ .gate g
  sealed : ∀ g ∈ dead, ∀ k, Wire.gate g ∈ args C k → ∃ c, Fixed C i j b (.gate k) c
  saved : ∀ g ∈ paid, g ∉ dead → Saved C i j b g

namespace Gain

def labels (p : Gain C E) : Finset (Fin n) := {p.i,p.j}

lemma label_count (p : Gain C E) : p.labels.card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

lemma paid_count (p : Gain C E) : p.paid.card = 3*p.labels.card+1 := p.count

lemma label_sub (p : Gain C E) : p.labels ⊆ E := insert_subset p.left (singleton_subset_iff.mpr p.right)

end Gain

abbrev spent (A : Finset (Gain C E)) := A.biUnion Gain.paid
abbrev used (A : Finset (Gain C E)) := A.biUnion Gain.labels

structure Pack (A : Finset (Gain C E)) : Prop where
  gates : (A : Set (Gain C E)).PairwiseDisjoint Gain.paid
  labels : (A : Set (Gain C E)).PairwiseDisjoint Gain.labels

/-- A two-label gain needs no dead gate. A one-label gain can mark one. -/
def Capped (p : Gain C E) : Prop := p.dead.card + p.labels.card ≤ 2

structure Saturated (A : Finset (Gain C E)) : Prop extends Pack A where
  limited : ∀ p : Gain C E, Capped p →
    Disjoint p.paid (spent A) → Disjoint p.labels (used A) → False

structure Full (A : Finset (Gain C E))  : Prop extends Pack A where
  maximal : ∀ p : Gain C E, Disjoint p.paid (spent A) → Disjoint p.labels (used A) → False

variable {A : Finset (Gain C E)}

lemma Pack.sub (h : Pack A) {B : Finset (Gain C E)} (hb : B ⊆ A) : Pack B :=
  ⟨fun _ ha _ hb' e => h.gates (hb ha) (hb hb') e,
   fun _ ha _ hb' e => h.labels (hb ha) (hb hb') e⟩

lemma Pack.bounds (h : Pack A) :
    (spent A).card = 3*(used A).card+A.card ∧ (used A).card ≤ 2*A.card := by
  unfold spent used
  rw [card_biUnion h.gates,card_biUnion h.labels]
  constructor
  · simp [Gain.paid_count,sum_add_distrib,mul_sum]
  exact (sum_le_sum fun p _ => p.label_count).trans_eq (by simp [mul_comm])

lemma Pack.size (h : Pack A) : A.card ≤ C.size := by
  have hs : (spent A).card ≤ C.size := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have := h.bounds
  omega

lemma Full.saturated (h : Full A) : Saturated A :=
  ⟨h.toPack,fun p _ => h.maximal p⟩

instance : Coe (Full A) (Saturated A) := ⟨Full.saturated⟩

theorem maximal_for (C : Circuit signature n 1) (E : Finset (Fin n))
    (P : Gain C E → Prop) :
    ∃ A : Finset (Gain C E), Pack A ∧ (∀ p ∈ A, P p) ∧
      ∀ p : Gain C E, P p → Disjoint p.paid (spent A) → Disjoint p.labels (used A) → False := by
  classical
  let H (k : ℕ) := ∃ A : Finset (Gain C E), Pack A ∧ (∀ p ∈ A, P p) ∧ A.card = k
  have h0 : H 0 := ⟨∅,⟨by simp,by simp⟩,by simp,rfl⟩
  obtain ⟨A,hA,hf,he⟩ := Nat.findGreatest_spec (Nat.zero_le C.size) h0
  refine ⟨A,hA,hf,?_⟩
  intro p hc hp hq
  have hd (a : Gain C E) (ha : a ∈ A) : Disjoint p.paid a.paid :=
    hp.mono_right (subset_biUnion_of_mem Gain.paid ha)
  have hl (a : Gain C E) (ha : a ∈ A) : Disjoint p.labels a.labels :=
    hq.mono_right (subset_biUnion_of_mem Gain.labels ha)
  have hnot : p ∉ A := fun h => (disjoint_left.mp (hl p h))
    (show p.i ∈ p.labels by simp [Gain.labels]) (by simp [Gain.labels])
  have hh : Pack (insert p A) := by
    constructor
    · rw [coe_insert]
      exact Set.PairwiseDisjoint.insert hA.gates (fun a ha _ => hd a ha)
    rw [coe_insert]
    exact Set.PairwiseDisjoint.insert hA.labels (fun a ha _ => hl a ha)
  have hs : ∀ q ∈ insert p A, P q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact hc
    exact hf _ h
  have hb := Nat.le_findGreatest hh.size (show H (insert p A).card from ⟨_,hh,hs,rfl⟩)
  rw [card_insert_of_notMem hnot,he] at hb
  omega

theorem capped_exists (C : Circuit signature n 1) (E : Finset (Fin n)) :
    ∃ A : Finset (Gain C E), Saturated A ∧ ∀ p ∈ A, Capped p := by
  obtain ⟨A,hA,hc,hm⟩ := maximal_for C E Capped
  exact ⟨A,⟨hA,hm⟩,hc⟩

theorem full_exists (C : Circuit signature n 1) (E : Finset (Fin n)) :
    ∃ A : Finset (Gain C E), Full A := by
  obtain ⟨A,hA,_,hm⟩ := maximal_for C E (fun _ => True)
  exact ⟨A,hA,fun p => hm p trivial⟩

end QGCT.Quantum.Surplus
