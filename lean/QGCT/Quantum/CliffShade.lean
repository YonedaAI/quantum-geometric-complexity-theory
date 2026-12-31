module

public import QGCT.Quantum.CliffColor

/-!
# A region fixed by assigning just one polarity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q : Fin C.size} {p : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {U V L M : Finset (Fin C.size)}
    {B : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- L consists of direct leaves, M of internal sites and B of their direct
users outside the region. S lists the assigned labels. -/
structure Shade (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (S : Finset (Fin n)) (b : Bool) (L M B : Finset (Fin C.size)) :
    Prop extends D.Six k P X Y T U V F where
  chosen : S ⊆ T
  leaves : L ⊆ U
  sites : M ⊆ V
  outer : B ⊆ F
  polarity : ∀ i ∈ S, ∃ g ∈ L, ∃ p, D.Pair g b (.input i) p
  value : ∀ g ∈ L, ∃ i ∈ S, ∃ p, D.Pair g b (.input i) p
  reaches : ∀ g ∈ L ∪ M, ∃ q ∈ L, q ≤ g
  derives : ∀ g ∈ L ∪ M, ∀ x, π x → (∀ r ∈ U ∪ V, Fixed x D.z (D.context r)) →
    (∀ q ∈ L, q ≤ g → sig C q x = b) → sig C g x = b
  direct_use : ∀ q ∈ B, ∃ g ∈ M, q ∈ D.exits g
  after : ∀ g ∈ L ∪ M, D.exits g ⊆ B ∪ (U ∪ V)

open Fringe (tint)

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

lemma tinted : (tint D U T true).card + (tint D U T false).card = 6 := by
  have hd : Disjoint (tint D U T true) (tint D U T false) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hi,g,hg,_,hp⟩ := mem_filter.mp hi
    obtain ⟨_,h,hh,_,hq⟩ := mem_filter.mp hj
    have eq := a.unique_leaf _ (a.targets hi) _ hg _ hh hp.left hq.left
    subst h
    exact (by decide : true ≠ false) (hp.bit hq)
  have hu : tint D U T true ∪ tint D U T false = T := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro i hi
    obtain ⟨g,hg,he⟩ := a.represented hi
    obtain ⟨_,ht⟩ := twins_of_double (a.targets hi) he
    obtain ⟨c,p,hp⟩ := a.pair (mem_sdiff.mp (a.targets hi)).1 ht
    cases c
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,g,hg,p,hp⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,g,hg,p,hp⟩)
  rw [← card_union_of_disjoint hd,hu,a.size]

variable {φ : Fin C.size → Bool}

lemma shade (h : ∀ g ∈ U ∪ V, hue D U V T g (φ g)) (b : Bool) :
    D.Shade k P X Y T U V F (tint D U T b) b (U.filter (fun g => φ g = b))
      (V.filter (fun g => φ g = b))
      (F.filter fun q => ∃ g ∈ V, φ g = b ∧ q ∈ D.exits g) := by
  have hl (g) (hg : g ∈ U.filter (fun g => φ g = b) ∪ V.filter (fun g => φ g = b)) :
      g ∈ U ∪ V ∧ φ g = b := by
    rw [← filter_union] at hg
    exact mem_filter.mp hg
  have correspond (g) (hg : g ∈ U) : signal D U T g b ↔ φ g = b := by
    obtain ⟨_,i,hi,p,hp⟩ := (h _ (mem_union_left _ hg)).1 hg
    constructor
    · rintro ⟨_,_,_,_,he⟩
      exact hp.bit he
    intro he
    exact ⟨hg,i,hi,p,he ▸ hp⟩
  refine ⟨a,filter_subset _ _,filter_subset _ _,filter_subset _ _,filter_subset _ _,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,g,hg,p,hp⟩ := mem_filter.mp hi
    exact ⟨g,mem_filter.mpr ⟨hg,(correspond _ hg).mp ⟨hg,i,hi,p,hp⟩⟩,p,hp⟩
  · intro g hg
    obtain ⟨hu,he⟩ := mem_filter.mp hg
    obtain ⟨_,i,hi,p,hp⟩ := (correspond _ hu).mpr he
    exact ⟨i,mem_filter.mpr ⟨hi,g,hu,p,hp⟩,p,hp⟩
  · intro g hg
    obtain ⟨h₁,h₂⟩ := hl _ hg
    obtain ⟨r,hr,he⟩ := (h _ h₁).2.1
    exact ⟨r,mem_filter.mpr ⟨hr.1,(correspond _ hr.1).mp (h₂ ▸ hr)⟩,he⟩
  · intro g hg x px hx ht
    obtain ⟨h₁,h₂⟩ := hl _ hg
    have hh : hue D U V T g b := h₂ ▸ h _ h₁
    exact hh.2.2 _ px hx (fun _ hr => ht _
      (mem_filter.mpr ⟨hr.1,(correspond _ hr.1).mp hr⟩))
  · intro q hq
    obtain ⟨_,g,hg,he,hq'⟩ := mem_filter.mp hq
    exact ⟨g,mem_filter.mpr ⟨hg,he⟩,hq'⟩
  intro g hg q hq
  obtain ⟨h₁,h₂⟩ := hl _ hg
  rcases mem_union.mp h₁ with hu|hv
  · exact mem_union_right _ (mem_union_right _ (a.users _ hu hq))
  rcases mem_union.mp (a.interior_exits (mem_union_right _ hv) hq) with hf|hp
  · exact mem_union_left _ (mem_filter.mpr ⟨hf,g,hv,h₂,hq⟩)
  exact mem_union_right _ hp

end Six

end QGCT.Quantum.Residual.Frame
