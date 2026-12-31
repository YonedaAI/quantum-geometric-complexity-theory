module

public import QGCT.Quantum.ResidualMove

/-!
# Placing all pending controls and companion edges
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

structure Secured (A : Device univ X p ∅ S read) (B : Finset (Fin m))
    (U : Fin (m*m) → Finset (Fin m)) (z : BitString (m*m)) : Prop where
  outer : ∀ a ∈ X ∪ B, ∀ b ∈ X ∪ B, ¬ (a ∈ X ∧ b ∈ X) →
    ∀ s x, A.word s x (edge a b) = z (edge a b)
  away : ∀ i ∈ S, Disjoint (U i) X
  guards : ∀ i ∈ S, ∀ a ∈ U i, ∀ b ∈ U i, a ≠ b → edge a b ≠ i →
    ∀ s x, A.word s x (edge a b) = z (edge a b)

theorem secure {A : Device D X p ∅ S read} (h : Pending A B W L U z)
    (hm : D.card+2*W.card ≤ m) : ∃ C : Device univ X p ∅ S read, Secured C B U z := by
  obtain ⟨C,h₁,h₂⟩ := padding A z h.apart hm
  have hp : p ∉ W := disjoint_left.mp h.apart A.backup
  have hp' : p ∉ X ∪ B := notMem_union.mpr ⟨A.clean,fun e => hp (h.common e)⟩
  have hs : X ∪ B ⊆ D ∪ W := union_subset_union A.sub h.common
  refine ⟨C,?_,?_,?_⟩
  · intro a ha b hb hn s x
    have hW : a ∈ W ∨ b ∈ W := by
      rcases mem_union.mp ha with ha|ha
      · rcases mem_union.mp hb with hb|hb
        · exact (hn ⟨ha,hb⟩).elim
        exact Or.inr (h.common hb)
      exact Or.inl (h.common ha)
    exact Bool.eq_iff_iff.mpr ((C.word_edge _ _ _ _).trans (h₂ _ (hs ha) _ (hs hb)
      (ne_of_mem_of_not_mem ha hp') (ne_of_mem_of_not_mem hb hp') hW s x))
  · exact fun i hi => disjoint_left.mpr fun _ e => (h.safe _ hi _ e).2.1
  intro i hi a ha b hb ne he s x
  obtain ⟨ha,_,na,sa⟩ := h.safe i hi a ha
  obtain ⟨hb,_,nb,sb⟩ := h.safe i hi b hb
  apply Bool.eq_iff_iff.mpr
  rw [C.word_edge]
  by_cases hw : a ∈ W ∨ b ∈ W
  · exact h₂ a ha b hb na nb hw s x
  obtain ⟨hw₁,hw₂⟩ := not_or.mp hw
  have ea := sa.resolve_left hw₁
  have eb := sb.resolve_left hw₂
  have hab : back i = edge a b := by
    obtain ⟨⟨u,w⟩,rfl⟩ := (finProdFinEquiv : Arc m ≃ _).surjective i
    change edge a b ≠ edge u w at he
    change a = (pair (edge u w)).1 ∨ a = (pair (edge u w)).2 at ea
    change b = (pair (edge u w)).1 ∨ b = (pair (edge u w)).2 at eb
    change back (edge u w) = edge a b
    simp only [back_edge,pair_edge] at *
    grind
  obtain ⟨a',ha',b',hb',hn,_,eq,hv⟩ := h.reverse _ hi
  have eq' := congrArg pair (eq.symm.trans hab)
  simp only [pair_edge,Prod.mk.injEq] at eq'
  obtain ⟨rfl,rfl⟩ := eq'
  exact (h₁ _ ha' _ hb' hn s x).trans (hv s x)

theorem before_install (h : Pending A B W L U z) (ho : Offers L U B k)
    (hs : ∀ i ∈ L, (U i).card ≤ t) (hk : k ≤ m)
    (hr : ∀ q ∈ R, q.1 ∈ D ∧ q.2 ∈ D ∧ q.1 ≠ p ∧ ¬(q.1 ∈ X ∧ q.2 ∈ X))
    (hm : D.card+2*W.card+(4+2*t)*R.card ≤ k) :
    ∃ E W', D ⊆ E ∧ E.card+2*W'.card ≤ k ∧
      ∃ T ⊆ L, ∃ C : Device E X p ∅ T read, Pending C B W' L U z := by
  induction R using Finset.induction_on generalizing S D W with
  | empty =>
    refine ⟨D,W,le_rfl,?_,S,h.chosen,A,h⟩
    omega
  | @insert r R hr' ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨ha,hb,hn,hx⟩ := hr (a,b) (mem_insert_self _ _)
    rw [card_insert_of_notMem hr',Nat.mul_succ] at hm
    obtain ⟨u,w,hu,hw,ne,he,hf⟩ := ho (D ∪ W) ((card_union_le _ _).trans (by omega))
    have hp (x y) (hxy : (x,y) ∈ R) : x ∈ D ∧ y ∈ D := by
      obtain ⟨e,f,_⟩ := hr (x,y) (mem_insert_of_mem hxy)
      exact ⟨e,f⟩
    obtain ⟨E,Y,he',hs',C,hC⟩ := move h ha hb hn hx hp hu hw ne he hf (hs _ he) (by omega)
    obtain ⟨G,F,hG,hF,T,hT,A',ha'⟩ := ih hC (by
      intro r ht
      obtain ⟨e,f,u,v⟩ := hr _ (mem_insert_of_mem ht)
      exact ⟨he' e,he' f,u,v⟩) (by omega)
    exact ⟨G,F,he'.trans hG,hF,T,hT,A',ha'⟩

theorem install (h : Pending A B W L U z) (ho : Offers L U B k)
    (hs : ∀ i ∈ L, (U i).card ≤ t) (hk : k ≤ m)
    (hr : ∀ q ∈ R, q.1 ∈ D ∧ q.2 ∈ D ∧ q.1 ≠ p ∧ ¬(q.1 ∈ X ∧ q.2 ∈ X))
    (hm : D.card+2*W.card+(4+2*t)*R.card ≤ k) :
    ∃ T ⊆ L, ∃ C : Device univ X p ∅ T read, Secured C B U z := by
  obtain ⟨E,W',_,he,T,ht,C,hC⟩ := before_install h ho hs hk hr hm
  exact ⟨T,ht,secure hC (he.trans hk)⟩

end QGCT.Quantum.Residual
