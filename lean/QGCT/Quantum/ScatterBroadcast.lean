module

public import QGCT.Quantum.ScatterProjection

/-!
# Programming exactly two high out-degrees

The selected pair sends to every other vertex. Both receive from the
sink. All other vertices send to the sink. Data in the remaining
square are arbitrary, with the diagonal ignored.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel

variable {x y : BitString (m*m)} {k l : Fin 16}

namespace Blocks

variable (B : Blocks m)

def pair (i : Fin 20) (k : Fin 16) := ({B.anchor i,B.select i k} : Finset (Fin m))

lemma pair_sub (i k) : B.pair i k ⊆ B.spare i :=
  insert_subset (B.anchor_mem _) (singleton_subset_iff.mpr (B.select_mem _ _))

lemma sink_off (i k) : B.sink i ∉ B.pair i k :=
  by simp [pair,(B.anchor_sink i).symm,B.sink_ne i i k]

lemma pair_card (i k) : (B.pair i k).card = 2 := card_pair (B.anchor_ne _ _ _)

def Link (i : Fin 20) (k : Fin 16) (v u : Fin m) :=
  (v ∈ B.pair i k ∧ u ∉ B.pair i k) ∨ (v ≠ B.sink i ∧ u = B.sink i) ∨
    (v = B.sink i ∧ u ∈ B.pair i k)

open Classical in
def graph (i : Fin 20) (k : Fin 16) (w : B.Point i → Bool) : BitString (m*m) :=
  fun e => if h : e ∈ B.data i then w ⟨e,h⟩ else
    decide (B.Link i k (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2)

variable {w : B.Point i → Bool}

lemma entry (a : B.Point i) : B.graph i k w a.val = w a := by simp [graph,a.property]

lemma mixing (k) (w z : B.Point i → Bool) :
    mix D (B.graph i k w) (B.graph i k z) = B.graph i k (stitch (B.side i D) w z) := by
  funext e
  by_cases h : e ∈ B.data i
  · simp [graph,mix,stitch,h]
  simp [graph,mix,h]

lemma clean {k} (h : edge v u ∈ B.data i) : ¬B.Link i k v u := by
  obtain ⟨_,hv,hu⟩ := B.data_iff.mp h
  rintro (⟨he,_⟩|⟨_,rfl⟩|⟨rfl,_⟩)
  · exact hv (B.pair_sub _ _ he)
  · exact hu (B.sink_mem _)
  exact hv (B.sink_mem _)

lemma edge_iff : B.graph i k w (edge v u) = true ↔
    (∃ h : edge v u ∈ B.data i, w ⟨_,h⟩ = true) ∨ B.Link i k v u := by
  by_cases h : edge v u ∈ B.data i
  · simp [graph,h,B.clean (k:=k) h]
  simp [graph,h,edge] at *

lemma link (h : B.Link i k v u) : B.graph i k w (edge v u) = true := B.edge_iff.mpr (Or.inr h)

lemma positive (i k) (w : B.Point i → Bool) : Panel.positive m (B.graph i k w) = true := by
  apply positive_iff.mpr
  intro v
  have hs := B.sink_off i k
  have ha : B.anchor i ∈ B.pair i k := mem_insert_self _ _
  constructor
  · by_cases hv : v = B.sink i
    · subst v
      exact ⟨_,B.anchor_sink i,B.link (Or.inr (Or.inr ⟨rfl,ha⟩))⟩
    exact ⟨_,Ne.symm hv,B.link (Or.inr (Or.inl ⟨hv,rfl⟩))⟩
  by_cases hv : v ∈ B.pair i k
  · exact ⟨_,(ne_of_mem_of_not_mem hv hs).symm,B.link (Or.inr (Or.inr ⟨rfl,hv⟩))⟩
  exact ⟨_,ne_of_mem_of_not_mem ha hv,B.link (Or.inl ⟨ha,hv⟩)⟩

end Blocks

end QGCT.Quantum.Scatter
