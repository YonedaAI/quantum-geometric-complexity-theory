module

public import QGCT.Catalog.Bridge

/-!
# Many mutually disjoint translations of a short walk

A translation flips a constant mask disjoint from the three changes
along the walk. It stays a legal walk, and both endpoints have legal
edges to their respective translates. Different masks produce disjoint
sets of intermediate vertices.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

/-- No matter which three supports are excluded, many constant masks remain. -/
def Rich (Q : Family m) (k : ℕ) :=
  ∀ (f : BooleanFunction m) (D E F : Set (BitString m)), D ∈ Q → E ∈ Q → F ∈ Q →
    ∃ t : Fin k ↪ Set (BitString m), ∀ i,
      t i ∈ Q ∧ Flat f (t i) ∧ Disjoint (D ∪ E ∪ F) (t i)

def shift (D : Set (BitString m)) (f g u v : BooleanFunction m) : Pool m :=
  flip D '' ({f,g,u,v} : Pool m)

theorem small_shift (D : Set (BitString m)) (f g u v : BooleanFunction m) :
    (shift D f g u v).ncard ≤ 4 := by
  have hu : ({f,g,u,v} : Pool m).ncard ≤ 4 := by
    refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  exact (Set.ncard_image_le (f := flip D) (s := {f,g,u,v})).trans hu

theorem separate {C : Set (BitString m)} (hd : Disjoint C D) (he : Disjoint C E)
    (h : D ≠ E) (ha : ∀ a ∈ ({f,g,u,v} : Pool m), ∀ x ∉ C, a x = f x) :
    Disjoint (shift D f g u v) (shift E f g u v) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,h₁,rfl⟩ ⟨b,h₂,hb⟩
  apply h
  ext x
  have hu := congrFun hb x
  by_cases hx : x ∈ C
  · exact iff_of_false (Set.disjoint_left.mp hd hx) (Set.disjoint_left.mp he hx)
  have hax := ha a h₁ x hx
  have hbx := ha b h₂ x hx
  by_cases hn : x ∈ D <;> by_cases hm : x ∈ E <;>
    simp [flip,hn,hm,hax,hbx] at hu ⊢

theorem Rich.paths (h : Rich Q k) (he : Edge Q f g) (he' : Edge Q g u) (he'' : Edge Q u v) :
    ∃ P : Fin k → Pool m, Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i, (P i).ncard ≤ 4) ∧ ∀ i R, P i ⊆ R → Bridge Q R f v := by
  obtain ⟨D,hD,hf,hg⟩ := he
  obtain ⟨E,hE,hg',hu⟩ := he'
  obtain ⟨F,hF,hu',hv⟩ := he''
  obtain ⟨t,ht⟩ := h f D E F hD hE hF
  refine ⟨fun i => shift (t i) f g u v, ?_, fun i => small_shift _ _ _ _ _, ?_⟩
  · intro i j hij
    apply separate (ht i).2.2 (ht j).2.2 (t.injective.ne hij)
    intro a ha x hx
    have h₁ : x ∉ D := fun h => hx (Or.inl (Or.inl h))
    have h₂ : x ∉ E := fun h => hx (Or.inl (Or.inr h))
    have h₃ : x ∉ F := fun h => hx (Or.inr h)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [←hv,←hu,←hg,flip,h₁,h₂,h₃]
  intro i R hr
  obtain ⟨hI,hi,hd⟩ := ht i
  have hd₁ : Disjoint D (t i) := hd.mono_left (Set.subset_union_left.trans Set.subset_union_left)
  have hd₂ : Disjoint E (t i) := hd.mono_left (Set.subset_union_right.trans Set.subset_union_left)
  have hd₃ : Disjoint F (t i) := hd.mono_left Set.subset_union_right
  have hstep₁ := shift_edge hD hf hd₁
  have hstep₂ := shift_edge hE hg' hd₂
  have hstep₃ := shift_edge hF hu' hd₃
  rw [hg] at hstep₁
  rw [hu] at hstep₂
  rw [hv] at hstep₃
  have hlast : Flat v (t i) := by
    rw [←hv,←hu,←hg]
    exact flat_flip (flat_flip (flat_flip hi hd₁.symm) hd₂.symm) hd₃.symm
  exact ⟨_,_,_,_,hr ⟨f,by simp,rfl⟩,hr ⟨g,by simp,rfl⟩,
    hr ⟨u,by simp,rfl⟩,hr ⟨v,by simp,rfl⟩,⟨_,hI,hi,rfl⟩,hstep₁,hstep₂,hstep₃,
    Edge.reverse ⟨_,hI,hlast,rfl⟩⟩

end Moves

end QGCT.Catalog
