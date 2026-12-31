module

public import QGCT.Quantum.TowerMarks

/-!
# Installing late addresses while preserving older tests
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m l : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p a b u v q : Fin m} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

variable {A : Device D X p ∅ S read} {v : BitString (m*m)}
    {M : Fin (m*m) → Finset (Fin (m*m))}

lemma packet_base (s : J) (ha : B ⊆ W) (hb : E ⊆ X) (hd : Disjoint D W)
    (hf : H ⊆ F)
    (hv : Varies x (packet A W F z s v) (flexibleSet E B H)) :
    packet A W F z s x = x := by
  have hs : flexibleSet E B H ⊆ flexibleSet D W F :=
    flex_mono (union_subset_union (hb.trans A.sub) ha) hf
  funext i
  by_cases e : i ∈ internal D ∩ arcInputs m
  · by_cases h : i ∈ internal X
    · exact own_packet _ h
    have hn : i ∉ flexibleSet E B H := by
      intro he
      rcases mem_union.mp he with hu|hu
      · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨h₁,h₂⟩ := internal_iff.mp hu
        obtain ⟨h₃,h₄⟩ := internal_iff.mp (mem_inter.mp e).1
        exact h (internal_iff.mpr
          ⟨hb ((mem_union.mp h₁).resolve_right fun q => disjoint_left.mp hd h₃ (ha q)),
           hb ((mem_union.mp h₂).resolve_right fun q => disjoint_left.mp hd h₄ (ha q))⟩)
      exact disjoint_left.mp loop_free hu (mem_inter.mp e).2
    rw [hv i hn]
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨ha,hb⟩ := internal_iff.mp (mem_inter.mp e).1
    have ne : a ≠ b := fun he => by subst b;exact loop_not_arc a (mem_inter.mp e).2
    apply Bool.eq_iff_iff.mpr
    rw [edge_packet _ ha hb ne,edge_packet _ ha hb ne]
    exact A.input _ _ _ _ _ ha hb (fun ha hb => (h (internal_iff.mpr ⟨ha,hb⟩)).elim)
  by_cases ht : i ∈ flexibleSet D W F
  · exact pass_packet s ht e
  exact (vary_packet s _ ht).trans ((vary_packet s _ ht).symm.trans
    (hv _ (fun h => ht (hs h))).symm)

lemma packet_guard (s : J) (R : Marks F l)
    (h : Pending A B W L (fun i => vertices (M i)) v)
    (hm : ∀ i ∈ L, Disjoint (M i) (loops F)) (hn : ∀ i ∈ L, i ∉ M i)
    (hb : E ⊆ X)
    (hv : Varies x (packet A W F z s (R.neutral v)) (flexibleSet E B (F \ R.pool)))
    (hc : Fixed x v (internal B \ loops F)) (hi : i ∈ S) :
    Fixed x v (M i) := by
  intro j hj
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨ha,hb'⟩ := incident hj
  obtain ⟨h₁,ha',_,sa⟩ := h.safe _ hi _ ha
  obtain ⟨h₂,hb'',_,sb⟩ := h.safe _ hi _ hb'
  have h₃ : edge a b ∉ loops F := disjoint_left.mp (hm _ (h.chosen hi)) hj
  by_cases hu : edge a b ∈ flexibleSet E B (F \ R.pool)
  · have ht := (mem_union.mp hu).resolve_right fun e => h₃ (image_mono _ sdiff_subset e)
    obtain ⟨hu,hv⟩ := internal_iff.mp ht
    exact hc _ (mem_sdiff.mpr ⟨internal_iff.mpr
      ⟨(mem_union.mp hu).resolve_left fun he => ha' (hb he),
       (mem_union.mp hv).resolve_left fun he => hb'' (hb he)⟩,h₃⟩)
  rw [hv _ hu]
  by_cases ht : edge a b ∈ internal D ∩ arcInputs m
  · obtain ⟨haD,hbD⟩ := internal_iff.mp (mem_inter.mp ht).1
    have ea := sa.resolve_left (disjoint_left.mp h.apart haD)
    have eb := sb.resolve_left (disjoint_left.mp h.apart hbD)
    have ne : a ≠ b := fun he => by subst b;exact loop_not_arc a (mem_inter.mp ht).2
    have ni : edge a b ≠ i := fun e => hn _ (h.chosen hi) (e ▸ hj)
    have he : back i = edge a b := by
      obtain ⟨⟨u,w⟩,rfl⟩ := (finProdFinEquiv : Arc m ≃ _).surjective i
      change edge a b ≠ edge u w at ni
      change a = (pair (edge u w)).1 ∨ a = (pair (edge u w)).2 at ea
      change b = (pair (edge u w)).1 ∨ b = (pair (edge u w)).2 at eb
      change back (edge u w) = edge a b
      simp only [back_edge,pair_edge] at *
      grind
    obtain ⟨a',_,b',_,_,_,e,eq⟩ := h.reverse _ hi
    have ee := congrArg pair (e.symm.trans he)
    simp only [pair_edge,Prod.mk.injEq] at ee
    obtain ⟨rfl,rfl⟩ := ee
    exact Bool.eq_iff_iff.mpr ((edge_packet _ haD hbD ne).trans (eq s _))
  rw [pass_packet _ (mem_union_left _ (internal_iff.mpr ⟨h₁,h₂⟩)) ht]
  exact ite_eq_right (fun e => h₃ (image_mono _ R.inside e))

end QGCT.Quantum.Residual.Tower
