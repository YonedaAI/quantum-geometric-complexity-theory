module

public import QGCT.Quantum.SurplusLabels

/-!
# A two-pin gain can be required to contain a fully fixed pair

For one pin we keep the previous allowance of one dead gate. For
two pins, both arguments of at least one paid binary gate must be
fixed, saving an additional input port in the boundary estimate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s t : Fin C.size} {b : Bool}

def BothFixed (C : Circuit signature n 1) (i j : Fin n) (b : Bool) (g : Fin C.size) :=
  Binary C g ∧ ∀ w ∈ args C g, ∃ c, Fixed C i j b w c

lemma BothFixed.of_pair {u w : Wire n C.size} {a c : Bool}
    (hg : Binary C g) (hp : Pair C g u w) (hs : Fixed C i j b u a)
    (ht : Fixed C i j b w c) : BothFixed C i j b g := by
  refine ⟨hg,?_⟩
  rw [hp.args_eq]
  intro t h
  rcases mem_insert.mp h with rfl|h
  · exact ⟨_,hs⟩
  rw [mem_singleton.mp h]
  exact ⟨_,ht⟩

def Tied (p : Gain C E) :=
  Capped p ∧ (p.i ≠ p.j → ∃ g ∈ p.paid, BothFixed C p.i p.j p.b g)

structure MaxTied (A : Finset (Gain C E)) : Prop extends Pack A where
  stop : ∀ p : Gain C E, Tied p →
    Disjoint p.paid (spent A) → Disjoint p.labels (used A) → False

lemma Saturated.tied (h : Saturated A) : MaxTied A :=
  ⟨h.toPack,fun p hp => h.limited p hp.1⟩

instance : Coe (Saturated A) (MaxTied A) := ⟨Saturated.tied⟩
instance : Coe (Full A) (MaxTied A) := ⟨fun h => h.saturated.tied⟩

theorem tied_exists (C : Circuit signature n 1) (E : Finset (Fin n)) :
    ∃ A : Finset (Gain C E), MaxTied A ∧ ∀ p ∈ A, Tied p := by
  obtain ⟨A,hA,ht,hm⟩ := maximal_for C E Tied
  exact ⟨A,⟨hA,hm⟩,ht⟩

namespace MaxTied

variable (a : MaxTied A)
include a

lemma limit_single (p : Gain C E) (hc : Capped p) (hs : p.i = p.j) :
    Disjoint p.paid (spent A) → Disjoint p.labels (used A) → False :=
  a.stop p ⟨hc,fun h => (h hs).elim⟩

lemma limit (hi : i ∈ E) (fi : i ∉ used A) (hj : j ∈ E) (fj : j ∉ used A)
    (hb : i ≠ j → ∃ g ∈ ready A i j b, BothFixed C i j b g) :
    (ready A i j b).card ≤ 3*({i,j} : Finset (Fin n)).card := by
  by_contra! e
  let R := ready A i j b
  have ht : ∃ T ⊆ R, T.card = 3*({i,j} : Finset (Fin n)).card+1 ∧
      (i ≠ j → ∃ g ∈ T, BothFixed C i j b g) := by
    by_cases ne : i ≠ j
    · obtain ⟨g,er,eg⟩ := hb ne
      obtain ⟨T,hg,hT,he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr er)
        (by rw [card_singleton];omega) (Nat.succ_le_iff.mpr e)
      exact ⟨T,hT,he,fun _ => ⟨g,hg (mem_singleton_self _),eg⟩⟩
    obtain ⟨T,hT,he⟩ := exists_subset_card_eq (Nat.succ_le_iff.mpr e)
    exact ⟨T,hT,he,fun h => (ne h).elim⟩
  obtain ⟨T,hT,he,hb'⟩ := ht
  let p : Gain C E := ⟨i,j,b,T,∅,hi,hj,he,by simp,by simp,
    fun _ hg _ => (mem_ready.mp (hT hg)).2⟩
  have hc : Capped p := by
    change (∅ : Finset (Fin C.size)).card+p.labels.card ≤ 2
    simpa using p.label_count
  refine a.stop p ⟨hc,hb'⟩ (disjoint_left.mpr (fun _ hg => (mem_ready.mp (hT hg)).1)) ?_
  apply disjoint_left.mpr
  intro x hx
  change x ∈ ({i,j} : Finset (Fin n)) at hx
  rcases mem_insert.mp hx with rfl|hx
  · exact fi
  rw [mem_singleton.mp hx]
  exact fj

lemma price_single (hi : i ∈ E) (fi : i ∉ used A) (b : Bool) :
    (ready A i i b).card ≤ 3 := by
  simpa using a.limit (b:=b) hi fi hi fi (fun h => (h rfl).elim)

lemma price_pair (u : Stem A i) (v : Stem A j)
    (hg : g ∈ ready A i j b) (hb : BothFixed C i j b g) :
    (ready A i j b).card ≤ 6 :=
  (a.limit u.mem u.free v.mem v.free (fun _ => ⟨g,hg,hb⟩)).trans
    (Nat.mul_le_mul_left 3 (show ({i,j} : Finset (Fin n)).card ≤ 2 from
      (card_insert_le _ _).trans (by simp)))

lemma tight_at (hi : i ∈ E) (fi : i ∉ used A)
    (hg : g ∈ ready A i i b) (hr : r ∈ ready A i i b) (hh : k ∈ ready A i i b)
    (hgr : g ≠ r) (hgk : g ≠ k) (hrk : r ≠ k) (ht : t ∈ ready A i i b) :
    t = g ∨ t = r ∨ t = k := by
  have hs : ({g,r,k} : Finset (Fin C.size)) ⊆ ready A i i b :=
    insert_subset hg (insert_subset hr (singleton_subset_iff.mpr hh))
  have he := eq_of_subset_of_card_le hs ((a.price_single hi fi b).trans
    (by rw [card_insert_of_notMem (by simp [hgr,hgk]),card_pair hrk]))
  rw [← he] at ht
  simpa using ht

end MaxTied

end QGCT.Quantum.Surplus
