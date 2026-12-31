module

public import QGCT.Quantum.CanopyJoin

/-!
# The union of all closed families of tree certificates in a region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {ρ : ℕ} {W : Finset (Fin C.size)}

/-- A region retains the unique non-direct users of its sites. -/
structure Zone (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (W : Finset (Fin C.size)) : Prop
    extends D.Dense k P X Y ρ where
  live : W ⊆ D.live
  size : ρ ≤ 6
  reach : ∀ g ∈ W, D.only g ∈ D.rest k X Y → D.only g ∈ D.exits g → D.only g ∈ W

/-- Every site has a tree certificate wholly contained in the set. -/
def wooded (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (B : Finset (Fin C.size)) :=
  ∀ g ∈ B, ∃ b T U J, D.Crown k P X Y ρ g b T U J ∧ U ⊆ B

def canopy (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (W : Finset (Fin C.size)) :=
  W.filter fun g => ∃ B, g ∈ B ∧ B ⊆ W ∧ D.wooded k P X Y ρ B

def outsideTrees (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (W : Finset (Fin C.size)) :=
  W \ D.canopy k P X Y ρ W

def tips (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (W : Finset (Fin C.size)) :=
  (D.canopy k P X Y ρ W).filter fun g => D.only g ∉ D.canopy k P X Y ρ W

lemma wooded.sub (h : D.wooded k P X Y ρ B) (hb : B ⊆ W) :
    B ⊆ D.canopy k P X Y ρ W :=
  fun _ e => mem_filter.mpr ⟨hb e,B,e,hb,h⟩

lemma wooded_canopy (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (W : Finset (Fin C.size)) :
    D.wooded k P X Y ρ (D.canopy k P X Y ρ W) := by
  intro g hg
  obtain ⟨B,hb,hs,hB⟩ := (mem_filter.mp hg).2
  obtain ⟨b,T,U,J,h,hu⟩ := hB _ hb
  exact ⟨b,T,U,J,h,hu.trans (hB.sub hs)⟩

lemma Crown.closure (F : D.Crown k P X Y ρ g b T U J) (hg : g ∈ W)
    (hs : U ⊆ insert g (D.canopy k P X Y ρ W)) : g ∈ D.canopy k P X Y ρ W := by
  refine mem_filter.mpr ⟨hg,_,mem_insert_self g (D.canopy k P X Y ρ W),
    insert_subset hg (filter_subset _ _),?_⟩
  intro h hh
  rcases mem_insert.mp hh with rfl|e
  · exact ⟨_,_,_,_,F,hs⟩
  obtain ⟨b',T',U',J',h',hu⟩ := D.wooded_canopy k P X Y ρ W _ e
  exact ⟨_,_,_,_,h',hu.trans (subset_insert _ _)⟩

namespace Zone

variable (a : D.Zone k P X Y ρ W)

include a

lemma included : W ∩ D.frontline k X Y ⊆ D.canopy k P X Y ρ W := by
  intro g hg
  obtain ⟨hw,hf⟩ := mem_inter.mp hg
  obtain ⟨i,b,F⟩ := a.leaf hf
  exact F.closure hw (singleton_subset_iff.mpr (mem_insert_self _ _))

lemma single_step (hg : g ∈ D.canopy k P X Y ρ W) : D.exits g = {D.only g} := by
  obtain ⟨_,_,_,_,F,_⟩ := D.wooded_canopy k P X Y ρ W _ hg
  exact F.only_exit a.toDense

lemma node_step (hg : g ∈ D.canopy k P X Y ρ W) : D.only g ∈ D.exits g := by
  rw [a.single_step hg]
  simp

lemma step_rest (hg : g ∈ D.canopy k P X Y ρ W) : D.only g ∈ D.rest k X Y :=
  a.outside (live_exit (a.node_step hg)) (a.single_step hg)

lemma tip_step (hg : g ∈ D.tips k P X Y ρ W) : D.only g ∈ D.outsideTrees k P X Y ρ W := by
  obtain ⟨hn,he⟩ := mem_filter.mp hg
  exact mem_sdiff.mpr ⟨a.reach _ (mem_filter.mp hn).1 (a.step_rest hn) (a.node_step hn),he⟩

lemma tip_large (hg : g ∈ D.tips k P X Y ρ W) (hh : h ∈ D.tips k P X Y ρ W)
    (F : D.Crown k P X Y ρ g b T U J) (G : D.Crown k P X Y ρ h c S V L)
    (hu : U ⊆ D.canopy k P X Y ρ W) (hv : V ⊆ D.canopy k P X Y ρ W)
    (hn : g ≠ h) (he : D.only g = D.only h) :
    ρ+1 ≤ T.card+S.card := by
  have h₁ := a.node_step (mem_filter.mp hg).1
  have h₂ := a.node_step (mem_filter.mp hh).1
  rw [← he] at h₂
  obtain rfl := F.orientation a.toDense G h₁ h₂
  by_contra! h
  have := a.size
  have H := F.together a.toDense G h₁ h₂ hn (by omega) (by omega)
  exact (mem_filter.mp hg).2 (H.closure (mem_sdiff.mp (a.tip_step hg)).1
    (insert_subset_insert _ (union_subset hu hv)))

omit a in
lemma singleton_out (hs : q ∈ W) (hq : q ∈ D.rest k X Y)
    (he : Wire.input i ∈ (D.form q).deps) : q ∈ D.outsideTrees k P X Y ρ W := by
  refine mem_sdiff.mpr ⟨hs,?_⟩
  intro h
  obtain ⟨_,_,_,_,F,_⟩ := D.wooded_canopy k P X Y ρ W _ h
  rcases F.shape with e|⟨_,_,_,hp⟩
  · exact (mem_sdiff.mp hq).2 e
  rw [hp.deps] at he
  simp at he

end Zone

end Frame
end QGCT.Quantum.Residual
