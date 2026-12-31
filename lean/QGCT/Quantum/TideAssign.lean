module

public import QGCT.Quantum.TidePack

/-!
# Assigning control labels and local contexts to pivots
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

variable {L M : Finset (D.PairedCut k e)}
    {μ : Fin n → Fin n} {N : Fin n → Finset (Fin n)}

def Prepared (L : Finset (D.PairedCut k e)) (μ : Fin n → Fin n)
    (N : Fin n → Finset (Fin n)) :=
  ∀ a ∈ L, μ a.pivot = a.mate ∧ N a.pivot = a.pins

lemma Packed.prepare (p : Packed L) : ∃ μ N, Prepared L μ N := by
  rcases eq_empty_or_nonempty L with rfl|⟨d,_⟩
  · exact ⟨id,fun _ => ∅,by simp [Prepared]⟩
  let _ : Nonempty (D.PairedCut k e) := ⟨d⟩
  have h (i) (hi : i ∈ pivots L) : ∃ a ∈ L, a.pivot = i := mem_image.mp hi
  choose! f hf hv using h
  refine ⟨fun i => (f i).mate,fun i => (f i).pins,?_⟩
  intro a ha
  have hm : a.pivot ∈ pivots L := mem_image_of_mem _ ha
  have he : f a.pivot = a := p.chooses (hf _ hm) ha (hv _ hm)
  simp [he]

lemma Packed.split (p : Packed L) : Disjoint (pivots L) (mates L) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,he⟩ := mem_image.mp hj
  have h := p.label_unique ha hb a.pivot_mem (he ▸ b.mate_mem)
  subst b
  exact a.different he.symm

lemma Packed.values (p : Packed L) : ∃ z : BitString n, ∀ a ∈ L, z a.mate = a.bit := by
  rcases eq_empty_or_nonempty L with rfl|⟨d,_⟩
  · exact ⟨D.z,by simp⟩
  let _ : Nonempty (D.PairedCut k e) := ⟨d⟩
  have h (i) (hi : i ∈ mates L) : ∃ a ∈ L, a.mate = i := mem_image.mp hi
  choose! f hf hv using h
  refine ⟨fun i => (f i).bit,?_⟩
  intro a ha
  have hm : a.mate ∈ mates L := mem_image_of_mem _ ha
  exact congrArg bit (p.controls (hf _ hm) ha (hv _ hm))

namespace Prepared
variable (prep : Prepared L μ N)
include prep

lemma shares (hs : J ⊆ L) : Prepared J μ N := fun _ h => prep _ (hs h)

lemma image : (pivots L).image μ = mates L := by
  rw [pivots,image_image]
  exact image_congr fun _ h => (prep _ h).1

lemma inj (p : Packed L) : Set.InjOn μ ↑(pivots L) := by
  intro i hi j hj he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [(prep _ ha).1,(prep _ hb).1] at he
  exact congrArg pivot (p.controls ha hb he)

lemma restrict (hs : S ⊆ pivots L) :
    ∃ J ⊆ L, S = pivots J ∧ S.image μ = mates J := by
  let J := L.filter fun a => a.pivot ∈ S
  have hj : J ⊆ L := filter_subset _ _
  have he : S = pivots J := by
    refine Subset.antisymm ?_ (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hs hi)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,hi⟩)
  exact ⟨J,hj,he,by rw [he,(prep.shares hj).image]⟩

end Prepared

end PairedCut

end QGCT.Quantum.Residual.Frame
