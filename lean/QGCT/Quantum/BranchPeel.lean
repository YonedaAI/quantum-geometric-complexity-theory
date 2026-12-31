module

public import QGCT.Quantum.CanopyStage

/-!
# Bounded-depth removal of unused equations
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h : Fin C.size} {Y Y' W W' : Finset (Fin C.size)}

open scoped Classical

/-- Every old consumer is either replaced or scheduled for earlier removal.
Depth, rather than the total number of sites, determines the support cost. -/
def Layers (D : Frame C A π) (k : ℕ) (Y W : Finset (Fin C.size)) :=
  ∃ f : Fin C.size → ℕ, ∀ g ∈ W, f g < k ∧
    ∀ h ∈ D.readers (.gate g), h ∈ Y ∨ h ∈ W ∧ f g < f h

@[simp] lemma layers_empty (D : Frame C A π) (k) (Y) : D.Layers k Y ∅ :=
  ⟨fun _ => 0,by simp⟩

lemma Layers.join (a : D.Layers k Y W) (a' : D.Layers k Y' W') (h : Disjoint W W') :
    D.Layers k (Y ∪ Y') (W ∪ W') := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨p,hp⟩ := a'
  refine ⟨fun g => if g ∈ W then f g else p g,?_⟩
  intro g hg
  dsimp only
  rcases mem_union.mp hg with e|e
  · rw [ite_eq_left e]
    refine ⟨(hf _ e).1,?_⟩
    intro u hu
    rcases (hf _ e).2 _ hu with h|⟨h,ht⟩
    · exact Or.inl (mem_union_left _ h)
    exact Or.inr ⟨mem_union_left _ h,by rwa [ite_eq_left h]⟩
  rw [ite_eq_right (disjoint_right.mp h e)]
  refine ⟨(hp _ e).1,?_⟩
  intro u hu
  rcases (hp _ e).2 _ hu with hu|⟨hu,ht⟩
  · exact Or.inl (mem_union_right _ hu)
  exact Or.inr ⟨mem_union_right _ hu,by rwa [ite_eq_right (disjoint_right.mp h hu)]⟩

def peelCost : ℕ → ℕ → ℕ
  | 0, p => p
  | r+1, p => peelCost r (p*2+p*p)

theorem peel (hk : D.bounded P) (hp : D.Bound P)
    (hs : D.standard) (ha : D.aligned)
    (h : D.Layers k ∅ W) (hw : W ⊆ D.live) (ho : D.out ∉ W) :
    ∃ E : Frame C A π, E.standard ∧ E.aligned ∧ E.bounded (peelCost k P) ∧
      E.Bound (peelCost k P) ∧ E.live ⊆ D.live ∧ E.active = D.active ∧
      E.mass ⊆ D.mass \ W := by
  induction k generalizing P D W with
  | zero =>
    obtain ⟨f,hf⟩ := h
    refine ⟨D,hs,ha,hk,hp,le_rfl,rfl,fun g hg => mem_sdiff.mpr ⟨hg,fun t => ?_⟩⟩
    exact Nat.not_lt_zero _ (hf _ t).1
  | succ k ih =>
    obtain ⟨f,hf⟩ := h
    let T := W.filter fun g => f g = k
    have ht : T ⊆ W := filter_subset _ _
    have hd : D.Dead T := by
      refine ⟨ht.trans hw,?_,fun h => ho (ht h)⟩
      intro g hg v hv hv'
      obtain ⟨hl,hle⟩ := ((hf _ (ht hg)).2 v
        (mem_filter.mpr ⟨hv,hv'⟩)).resolve_left (notMem_empty _)
      have := (hf _ hl).1
      have := (mem_filter.mp hg).2
      omega
    let F := D.discard hd
    have hl : F.Layers k ∅ (W \ T) := by
      refine ⟨f,?_⟩
      intro g hg
      obtain ⟨hg,hn⟩ := mem_sdiff.mp hg
      have h₁ : f g ≠ k := fun e => hn (mem_filter.mpr ⟨hg,e⟩)
      refine ⟨by have := (hf _ hg).1;omega,?_⟩
      intro u hu
      obtain ⟨hu,hh⟩ := mem_filter.mp hu
      change Wire.gate g ∈ (D.erased T u).deps at hh
      change u ∈ D.live \ T at hu
      rw [erased,ite_eq_left hu] at hh
      obtain ⟨h₁,h₂⟩ := ((hf _ hg).2 u
        (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hh⟩)).resolve_left (notMem_empty _)
      exact Or.inr ⟨mem_sdiff.mpr ⟨h₁,(mem_sdiff.mp hu).2⟩,h₂⟩
    obtain ⟨E,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := ih
      (P:=P*2+P*P) (D:=F) (fun g => (D.discard_bounded hd hk g).trans (by omega))
      (fun g => (D.discard_bound hd hk hp g).trans (by omega))
      (standard_discard hd hs) (aligned_discard hd ha)
      hl (sdiff_subset_sdiff hw le_rfl) (fun h => ho (mem_sdiff.mp h).1)
    refine ⟨E,e₁,e₂,e₃,e₄,e₅.trans sdiff_subset,e₆,?_⟩
    intro g hg
    obtain ⟨hg,hn⟩ := mem_sdiff.mp (e₇ hg)
    obtain ⟨hh,he⟩ := mem_sdiff.mp (mass_discard hd hg)
    exact mem_sdiff.mpr ⟨hh,fun h => hn (mem_sdiff.mpr ⟨h,he⟩)⟩

end QGCT.Quantum.Residual.Frame
