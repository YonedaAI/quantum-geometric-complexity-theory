module

public import QGCT.Quantum.TideSupply

/-!
# Leaving a chosen companion arc free in every device mode
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k t d l : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p u v q : Fin m} {L S T : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {μ : Fin (m*m) → Fin (m*m)}
    {M : Fin (m*m) → Finset (Fin (m*m))} {U : Fin (m*m) → Finset (Fin m)}

open scoped Classical

def alternatives (μ : Fin (m*m) → Fin (m*m)) (M : Fin (m*m) → Finset (Fin (m*m)))
    (i : Fin (m*m)) := insert (μ i) (insert (back i) (M i))

lemma PairOffers.ordinary (h : PairOffers L μ U B (k+t))
    (hb : B ⊆ H) (ht : H.card ≤ t) :
    Offers (L.filter fun i => μ i ∈ eligible H) U H k := by
  intro D hd
  obtain ⟨u,w,hu,hw,ne,he,hh,hf⟩ := h (D ∪ H) ((card_union_le _ _).trans
    (Nat.add_le_add hd ht))
  have h₁ : eligible (D ∪ H) ⊆ eligible H :=
    inter_subset_inter le_rfl (internal_mono (compl_le_compl subset_union_right))
  exact ⟨u,w,(notMem_union.mp hu).1,(notMem_union.mp hw).1,ne,
    mem_filter.mpr ⟨he,h₁ hh⟩,fun _ a b => hb (hf _ a (mem_union_left _ b))⟩

/-- An address device in which each pivot has a distinct second
coordinate. This companion is neither the pivot nor its reverse. -/
structure PairedDevice (A : Device D X p ∅ S read) (H W : Finset (Fin m))
    (L : Finset (Fin (m*m))) (M : Fin (m*m) → Finset (Fin (m*m)))
    (μ : Fin (m*m) → Fin (m*m)) (z : BitString (m*m)) : Prop where
  pending : Pending A H W (L.filter fun i => μ i ∈ eligible H)
    (fun i => vertices (alternatives μ M i)) z
  distinct : Set.InjOn μ ↑L
  apart : Disjoint L (L.image μ)
  avoids : ∀ i ∈ L, μ i ≠ back i
  guard : ∀ i ∈ L, Disjoint (M i) (L.image μ)
  clean : ∀ i ∈ L, i ∉ M i
  arcs_pivot : L ⊆ arcInputs m
  arcs : L.image μ ⊆ arcInputs m

namespace PairedDevice

variable {A : Device D X p ∅ S read}
variable (a : PairedDevice A H W L M μ z)
include a

lemma sub : S ⊆ L := a.pending.chosen.trans (filter_subset _ _)

lemma on_board (hi : i ∈ S) :
    μ i ∈ internal (D ∪ W) ∧ μ i ∉ internal D ∧ μ i ∈ eligible H := by
  have h : μ i ∈ alternatives μ M i := mem_insert_self _ _
  have h₀ := (mem_filter.mp (a.pending.chosen hi)).2
  obtain ⟨⟨r,s⟩,he⟩ := finProdFinEquiv.surjective (μ i)
  change edge r s = μ i at he
  rw [← he] at h
  obtain ⟨hr,hs⟩ := incident h
  obtain ⟨hr',_,_,er⟩ := a.pending.safe _ hi _ hr
  obtain ⟨hs',_,_,es⟩ := a.pending.safe _ hi _ hs
  refine ⟨he ▸ internal_iff.mpr ⟨hr',hs'⟩,?_,h₀⟩
  intro hm
  rw [← he] at hm
  obtain ⟨hrD,hsD⟩ := internal_iff.mp hm
  have h₁ := er.resolve_left (disjoint_left.mp a.pending.apart hrD)
  have h₂ := es.resolve_left (disjoint_left.mp a.pending.apart hsD)
  have ne : r ≠ s := by
    intro e
    subst s
    exact loop_not_arc r (he.symm ▸ a.arcs (mem_image_of_mem _ (a.sub hi)))
  have hi' := a.sub hi
  have h₃ : edge r s ≠ i := fun h' =>
    disjoint_left.mp a.apart hi' (mem_image.mpr ⟨_,hi',he.symm.trans h'⟩)
  have h₄ : edge r s ≠ back i := he.symm ▸ a.avoids _ hi'
  obtain ⟨⟨u,w⟩,rfl⟩ := (finProdFinEquiv : Arc m ≃ _).surjective i
  change r = (pair (edge u w)).1 ∨ r = (pair (edge u w)).2 at h₁
  change s = (pair (edge u w)).1 ∨ s = (pair (edge u w)).2 at h₂
  change edge r s ≠ edge u w at h₃
  change edge r s ≠ back (edge u w) at h₄
  simp only [pair_edge,back_edge] at h₁ h₂ h₄
  grind

lemma off (hf : E ⊆ X) (hi : i ∈ S) :
    μ i ∉ flexibleSet E H F := by
  obtain ⟨_,hd,hh⟩ := a.on_board hi
  intro h
  rcases mem_union.mp h with h|h
  · exact hd (internal_mono (hf.trans A.sub) (inside hh h))
  exact disjoint_left.mp loop_free h (eligible_sub _ hh)

lemma pass (hi : i ∈ S) (s : J) :
    packet A W F y s x (μ i) = x (μ i) :=
  pass_packet s (mem_union_left _ (a.on_board hi).1)
    (fun h => (a.on_board hi).2.1 (mem_inter.mp h).1)

end PairedDevice

end QGCT.Quantum.Residual.Tower
