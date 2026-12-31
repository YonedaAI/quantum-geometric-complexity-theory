module

public import QGCT.Quantum.PairedSharing

/-!
# Four payments when the first successors are distinct
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {i j : Fin (m*m)}
    {T S W L : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {x y z : BitString (m*m)} {M : Assignment A}

open scoped Classical

open QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.PinCut (handled)

variable (f : Rigid A) (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))

namespace Sharing

variable (D : Sharing A)

def base (i : Fin (m*m)) : Finset (Fin C.size) := {D.signal i,D.share i,D.mate i}

def payment (i : Fin (m*m)) := insert (D.after i) (D.base i)

lemma reads (hi : i ∈ handled A) (hg : g ∈ D.base i) :
    g = D.signal i ∨ Reads C (D.key i) g := by
  simp only [base,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (D.branch i hi).1
  exact Or.inr (D.alternate i hi).2

lemma inside (hi : i ∈ handled A) (hg : g ∈ D.base i) : g ∈ reserved A := by
  rcases D.reads hi hg with rfl|h
  · exact mem_union_right _ (mem_bonus.mpr ⟨i,(mem_filter.mp hi).1,D.quiet i hi⟩)
  exact mem_union_left _ (mem_first.mpr ⟨_,D.selected_key _ hi,h⟩)

lemma outside (hi : i ∈ handled A) : D.after i ∉ reserved A :=
  mem_compl.mp (mem_sdiff.mp (D.next _ hi).1).1

include f in
lemma unique (hi : i ∈ handled A) (hj : j ∈ handled A)
    (eg : g ∈ D.base i) (eh : g ∈ D.base j) : i = j := by
  rcases D.reads hi eg with u|u <;> rcases D.reads hj eh with v|v
  · exact D.distinct hi hj (u.symm.trans v)
  · exact ((D.quiet i hi).2.1 (mem_first.mpr ⟨_,D.selected_key _ hj,u ▸ v⟩)).elim
  · exact ((D.quiet j hj).2.1 (mem_first.mpr ⟨_,D.selected_key _ hi,v ▸ u⟩)).elim
  exact D.inj hi hj ((independent f).distinct _ (D.selected_key _ hi) _
    (D.selected_key _ hj) _ u v)

lemma cost (hi : i ∈ handled A) : (D.payment i).card = 4 := by
  have h : D.after i ∉ D.base i := fun e => D.outside hi (D.inside hi e)
  have hh : D.signal i ∉ ({D.share i,D.mate i} : Finset _) := by
    intro he
    apply (D.quiet i hi).2.1
    refine mem_first.mpr ⟨D.key i,D.selected_key _ hi,?_⟩
    rcases mem_insert.mp he with e|e
    · exact e.symm ▸ (D.branch _ hi).1
    exact (mem_singleton.mp e).symm ▸ (D.alternate _ hi).2
  rw [payment,card_insert_of_notMem h,base,card_insert_of_notMem hh,
    card_pair (D.alternate _ hi).1]

include f in
lemma disjoint (hs : S ⊆ handled A) (hn : Set.InjOn D.after ↑S) :
    (↑S : Set (Fin (m*m))).PairwiseDisjoint D.payment := by
  intro i hi j hj ne
  refine disjoint_left.mpr ?_
  intro g hg he
  rcases mem_insert.mp hg with u|u <;> rcases mem_insert.mp he with v|v
  · exact ne (hn hi hj (u.symm.trans v))
  · exact D.outside (hs hi) (u ▸ D.inside (hs hj) v)
  · exact D.outside (hs hj) (v ▸ D.inside (hs hi) u)
  exact ne (D.unique f (hs hi) (hs hj) u v)

def restrict (hs : S ⊆ handled A) : Channels C S where
  key := D.key
  share := D.share
  signal := D.signal
  labels := hs.trans D.labels
  keys := fun _ hi => D.keys _ (hs hi)
  separate := fun _ hi h => D.separate _ (hs hi) (hs h)
  inj := D.inj.mono hs
  distinct := D.distinct.mono hs
  branch := fun _ hi => D.branch _ (hs hi)
  main := fun _ hi => D.main _ (hs hi)
  two := fun _ hi => D.two _ (hs hi)

include f in
theorem funded (hs : S ⊆ handled A) (hn : Set.InjOn D.after ↑S) :
    (D.restrict hs).Funded A := by
  refine ⟨fun _ hi => (retained (D.selected_key _ (hs hi))).free,
    D.payment,D.disjoint f hs hn,?_⟩
  intro i hi
  have h := hs hi
  refine ⟨D.cost h,?_⟩
  intro g hg
  rcases mem_insert.mp hg with rfl | e
  · refine ⟨(retained (D.selected_key _ h)).open2 (D.branch _ h).1 (D.next _ h).2,
      Or.inr ?_⟩
    intro z hz
    have u := Tripod.preset_input C (mem_singleton_self _) hz
    exact (u.force (D.branch _ h).2 (D.branch _ h).1).saved (D.next _ h).2
  refine ⟨Reclaim.clear f (D.inside h e),?_⟩
  rcases D.reads h e with rfl|he
  · exact Or.inl rfl
  exact Or.inr (fun _ hz => (Tripod.preset_input C (mem_singleton_self _) hz).saved he)

end Sharing

end QGCT.Quantum.Paired
