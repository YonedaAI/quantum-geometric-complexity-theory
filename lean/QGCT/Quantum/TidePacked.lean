module

public import QGCT.Quantum.TideCut

/-!
# Disjoint cuts with complementary controls
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

def Packed (J : Finset (D.PairedCut k e)) :=
  Set.Pairwise (J : Set (D.PairedCut k e)) fun a b => Disjoint a.labels b.labels ∧ Disjoint a.cover b.cover

def rawSet (J : Finset (D.PairedCut k e)) := J.biUnion labels
def pivots (J : Finset (D.PairedCut k e)) := J.image pivot
def mates (J : Finset (D.PairedCut k e)) := J.image mate
def interiors (J : Finset (D.PairedCut k e)) := J.biUnion inside

lemma pivot_mem (a : D.PairedCut k e) : a.pivot ∈ a.labels := mem_insert_self _ _
lemma mate_mem (a : D.PairedCut k e) : a.mate ∈ a.labels := mem_insert_of_mem (mem_singleton_self _)
lemma outer_mem (a : D.PairedCut k e) : a.outer ∈ a.region :=
  mem_union_right _ (mem_insert_self _ _)

lemma Packed.label_unique (p : Packed J) (ha : a ∈ J) (hb : b ∈ J)
    (hu : i ∈ a.labels) (hv : i ∈ b.labels) : a = b := by
  by_contra hn
  exact disjoint_left.mp (p ha hb hn).1 hu hv

lemma Packed.site_unique (p : Packed J) (ha : a ∈ J) (hb : b ∈ J)
    (hu : g ∈ a.region) (hv : g ∈ b.region) : a = b := by
  by_contra hn
  exact disjoint_left.mp (p ha hb hn).2 (a.subcover hu) (b.subcover hv)

lemma inside_sub (a : D.PairedCut k e) : a.inside ⊆ a.region := subset_union_left

lemma raw_active : rawSet J ⊆ D.active := biUnion_subset.mpr (fun a _ => a.active)

lemma pivot_sub : pivots J ⊆ rawSet J := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨_,ha,a.pivot_mem⟩

lemma mate_sub : mates J ⊆ rawSet J := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨_,ha,a.mate_mem⟩

lemma combined (hy : Varies x y (pivots J)) (hz : Varies y z (mates J)) :
    Varies x z (rawSet J) :=
  fun i hi => (hy i (fun h => hi (pivot_sub h))).trans (hz i (fun h => hi (mate_sub h)))

lemma source_live (a : D.PairedCut k e) : a.source ∈ D.live :=
  (D.prior _ _ (feeds a.left.right)).1

def remedy (a : D.PairedCut k e) (x y : BitString n) :=
  if sig C a.source x = sig C a.source y then x a.mate else x a.pivot

def Correct (a : D.PairedCut k e) (x y : BitString n) := y a.mate = a.remedy x y

end PairedCut

end QGCT.Quantum.Residual.Frame
