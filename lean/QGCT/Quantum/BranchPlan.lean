module

public import QGCT.Quantum.BranchPeel

/-!
# Batches with bounded layers of unused gates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x y z : BitString n} {g h q u v : Fin C.size}
    {Y Z H : Finset (Fin C.size)} {e : ℕ} {f : Form (Wire n C.size)} {X' : Finset (Fin n)}
    {r : Fin C.size} {W W' Y' Z' H' : Finset (Fin C.size)} {z' : BitString n}

open scoped Classical

/-- In addition to dead equations Z, remove the equations W whose
remaining users are scheduled for earlier deletion. Every edit excludes both sets as operands. -/
structure Plan (D : Frame C A π) (P : ℕ)
    (X : Finset (Fin n)) (Y Z H W : Finset (Fin C.size)) (z : BitString n) : Prop where
  active : X ⊆ D.active
  charged : Y ⊆ D.mass
  extra : W ⊆ D.mass
  apart : Disjoint Y W
  dead : Z ⊆ H
  paid : H ⊆ Y
  gain : 4*X.card ≤ H.card + W.card
  work : Y.card ≤ 3*H.card
  out : D.out ∉ Z ∪ W
  closes : ∀ q ∈ Z, D.readers (.gate q) ⊆ Y \ Z
  earlier : D.Layers 9 Y W
  edits : ∀ g ∈ Y \ Z, ∃ R Q f, D.EditAt 6 P X Y (Z ∪ W) H z g R Q f

lemma Batch.plan (a : D.Batch P X Y Z H z) (h : 4*X.card ≤ H.card) :
    D.Plan P X Y Z H ∅ z := by
  refine ⟨a.active,a.charged,empty_subset _,disjoint_empty_right _,a.dead,a.paid,
    by simpa,a.work,by simpa using a.out,a.closes,by simp,?_⟩
  intro g hg
  rw [union_empty]
  obtain ⟨R,Q,f,hR,h₁,hQ,h₂,he⟩ := a.edits _ hg
  exact ⟨R,Q,f,hR,h₁,hQ,h₂.trans (by decide),he⟩

namespace Plan

variable (a : D.Plan P X Y Z H W z) (b' : D.Plan P X' Y' Z' H' W' z')

include a

lemma zone : Z ∪ W ⊆ Y ∪ W := union_subset_union_left (a.dead.trans a.paid)

lemma ends (hq : q ∈ Z ∪ W) : D.readers (.gate q) ⊆ Y ∪ W := by
  rcases mem_union.mp hq with h|h
  · exact ((a.closes _ h).trans sdiff_subset).trans subset_union_left
  obtain ⟨f,hf⟩ := a.earlier
  intro g hg
  exact mem_union.mpr (((hf _ h).2 _ hg).imp_right And.left)

include b'

lemma merge_edits (hd : Disjoint (Y ∪ W) (Y' ∪ W')) (hx : Fixed y z X)
    (hg : g ∈ Y \ Z) :
    ∃ R Q f, D.EditAt 6 P (X ∪ X') (Y ∪ Y') ((Z ∪ Z') ∪ (W ∪ W')) (H ∪ H') y g R Q f := by
  obtain ⟨R,Q,f,hR,h₁,hQ,h₂,ho,hl,hp,hv⟩ := a.edits _ hg
  have e : Disjoint Y Y' := hd.mono subset_union_left subset_union_left
  refine ⟨R,Q,f,hR,h₁,hQ.trans subset_union_left,h₂,ho,?_,?_,?_⟩
  · intro h
    exact hl ((mem_union.mp h).resolve_right (fun h =>
      disjoint_left.mp e (mem_sdiff.mp hg).1 (b'.paid h)))
  · intro q hq
    obtain ⟨h₁,h₂,h₃,r,hr,h₄⟩ := hp q hq
    refine ⟨h₁,h₂,?_,r,mem_union_left _ hr,h₄⟩
    have hn : q ∉ Z' ∪ W' := fun h => disjoint_left.mp hd (mem_union_left _ hr)
      (b'.ends h (mem_filter.mpr ⟨D.mass_live (a.charged hr),h₄⟩))
    simp only [mem_union,not_or] at h₃ hn ⊢
    exact ⟨⟨h₃.1,hn.1⟩,h₃.2,hn.2⟩
  exact fun x px e u => hv x px e (fun i hi => (u _ hi).trans (hx i (hQ hi)))

theorem combine (hd : Disjoint (Y ∪ W) (Y' ∪ W')) (hx : Disjoint X X') :
    ∃ v, D.Plan P (X ∪ X') (Y ∪ Y') (Z ∪ Z') (H ∪ H') (W ∪ W') v := by
  let v := fun i => if i ∈ X then z i else z' i
  have e : Disjoint Y Y' := hd.mono subset_union_left subset_union_left
  have dw : Disjoint W W' := hd.mono subset_union_right subset_union_right
  have hh := e.mono a.paid b'.paid
  have hZ := a.dead.trans a.paid
  have hZ' := b'.dead.trans b'.paid
  refine ⟨v,union_subset a.active b'.active,union_subset a.charged b'.charged,
    union_subset a.extra b'.extra,?_,union_subset_union a.dead b'.dead,
    union_subset_union a.paid b'.paid,?_,?_,?_,?_,?_,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a.apart,
      hd.mono subset_union_left subset_union_right⟩,disjoint_union_right.mpr
      ⟨hd.symm.mono subset_union_left subset_union_right,b'.apart⟩⟩
  · rw [card_union_of_disjoint hx,card_union_of_disjoint hh,card_union_of_disjoint dw]
    have := a.gain
    have := b'.gain
    omega
  · rw [card_union_of_disjoint e,card_union_of_disjoint hh]
    have := a.work
    have := b'.work
    omega
  · have h := a.out
    have h' := b'.out
    simp only [mem_union,not_or] at h h' ⊢
    exact ⟨⟨h.1,h'.1⟩,h.2,h'.2⟩
  · intro q hq g hg
    rcases mem_union.mp hq with h|h
    · obtain ⟨h,h'⟩ := mem_sdiff.mp (a.closes _ h hg)
      exact mem_sdiff.mpr ⟨mem_union_left _ h,notMem_union.mpr
        ⟨h',fun f => disjoint_left.mp e h (hZ' f)⟩⟩
    obtain ⟨h,h'⟩ := mem_sdiff.mp (b'.closes _ h hg)
    exact mem_sdiff.mpr ⟨mem_union_right _ h,notMem_union.mpr
      ⟨fun f => disjoint_left.mp e (hZ f) h,h'⟩⟩
  · exact a.earlier.join b'.earlier dw
  intro g h
  obtain ⟨hg,hn⟩ := mem_sdiff.mp h
  obtain ⟨hn,hn'⟩ := notMem_union.mp hn
  rcases mem_union.mp hg with h|h
  · exact a.merge_edits b' hd (fun _ h => ite_eq_left h) (mem_sdiff.mpr ⟨h,hn⟩)
  rw [union_comm X,union_comm Y,union_comm Z,union_comm H,union_comm W]
  exact b'.merge_edits a hd.symm
    (fun _ h => ite_eq_right (fun u => disjoint_left.mp hx u h)) (mem_sdiff.mpr ⟨h,hn'⟩)

end Plan

end QGCT.Quantum.Residual.Frame
