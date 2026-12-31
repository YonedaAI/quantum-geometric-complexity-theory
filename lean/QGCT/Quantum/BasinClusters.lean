module

public import QGCT.Quantum.TripodRatio

/-!
# Partition of the inner gates into connected components

Ignore edge directions when forming components. A component is
indexed by its latest gate. The component containing a given gate is
the intersection of the closed sets containing that gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin


open scoped Classical

variable {n : ℕ} {C : Circuit signature n 1} {I H B : Finset (Fin C.size)}
    {g h y z : Fin C.size}

def Joined (C : Circuit signature n 1) (g h : Fin C.size) :=
  Feeds C g h ∨ Feeds C h g

def Closed (C : Circuit signature n 1) (I H : Finset (Fin C.size)) :=
  ∀ g ∈ I, ∀ h ∈ I, Joined C g h → (g ∈ H ↔ h ∈ H)

def piece (C : Circuit signature n 1) (I : Finset (Fin C.size)) (y : Fin C.size) :=
  I.filter (fun g => ∀ H, Closed C I H → (g ∈ H ↔ y ∈ H))

lemma piece_sub : piece C I y ⊆ I := filter_subset _ _

lemma self (hy : y ∈ I) : y ∈ piece C I y :=
  mem_filter.mpr ⟨hy,fun _ _ => Iff.rfl⟩

lemma same (hg : g ∈ piece C I y) : piece C I g = piece C I y := by
  ext r
  simp only [piece,mem_filter]
  exact and_congr_right fun _ => forall_congr' fun H => forall_congr' fun h =>
    iff_congr Iff.rfl ((mem_filter.mp hg).2 H h)

lemma joined (hg : g ∈ piece C I y) (hh : h ∈ I) (e : Joined C g h) :
    h ∈ piece C I y :=
  mem_filter.mpr ⟨hh,fun H hc =>
    (hc g (piece_sub hg) h hh e).symm.trans ((mem_filter.mp hg).2 H hc)⟩

lemma minimal (hb : B ⊆ piece C I y) (ne : B.Nonempty) (hc : Closed C I B) :
    piece C I y ⊆ B := by
  obtain ⟨u,hu⟩ := ne
  exact fun _ h => ((mem_filter.mp h).2 B hc).mpr (((mem_filter.mp (hb hu)).2 B hc).mp hu)

def peaks (C : Circuit signature n 1) (I : Finset (Fin C.size)) :=
  I.filter fun y => ∀ g ∈ piece C I y, g ≤ y

lemma unique (hy : y ∈ peaks C I) (hz : z ∈ peaks C I)
    (hg : g ∈ piece C I y) (hg' : g ∈ piece C I z) : y = z := by
  have he := (same hg).symm.trans (same hg')
  exact le_antisymm ((mem_filter.mp hz).2 _ (he ▸ self (mem_filter.mp hy).1))
    ((mem_filter.mp hy).2 _ (he.symm ▸ self (mem_filter.mp hz).1))

lemma separate (C : Circuit signature n 1) (I : Finset (Fin C.size)) :
    (↑(peaks C I) : Set (Fin C.size)).PairwiseDisjoint (piece C I) :=
  fun _ hy _ hz h => disjoint_left.mpr fun _ hg hg' => h (unique hy hz hg hg')

lemma partition (C : Circuit signature n 1) (I : Finset (Fin C.size)) :
    (peaks C I).biUnion (piece C I) = I := by
  apply Subset.antisymm (biUnion_subset.mpr (fun _ _ => piece_sub))
  intro g hg
  have h := self hg
  let y := (piece C I g).max' ⟨g,h⟩
  have hy : y ∈ piece C I g := max'_mem _ _
  have he := same hy
  refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨piece_sub hy,?_⟩,he.symm ▸ h⟩
  rw [he]
  exact fun _ hh => le_max' _ _ hh

end QGCT.Quantum.Basin
