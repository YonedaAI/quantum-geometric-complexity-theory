module

public import QGCT.Quantum.UniversalParity

/-!
# Accumulating a finite family of signals with shared intermediates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

lemma build_all [Fintype Y] (c : Y → ℕ)
    (h : ∀ i, ∀ {k}, ∀ p : Program signature n k, Produces p F →
      ∃ l, ∃ q : Program signature n l, Extends p q ∧ l ≤ k+c i ∧ Available q (G i)) :
    Build F G (∑ i, c i) := by
  intro k p hp
  suffices hh : ∀ S : Finset Y, ∃ l, ∃ q : Program signature n l,
      Extends p q ∧ l ≤ k+(∑ i ∈ S, c i) ∧ ∀ i ∈ S, Available q (G i) by
    obtain ⟨l,q,e,hl,hq⟩ := hh univ
    exact ⟨l,q,e,hl,fun i => hq _ (mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨k,p,.refl,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨l,q,e,hl,hq⟩ := ih
    obtain ⟨m,r,f,hm,hr⟩ := h i q (e.retains hp)
    refine ⟨m,r,e.trans f,?_,?_⟩
    · rw [sum_insert hi]
      omega
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact hr
    exact f.keep (hq j h')

lemma joined (h : Build F G d) (e : Build G H s) :
    Build F (Sum.elim F (Sum.elim G H)) (d+s) := by
  intro k p hp
  obtain ⟨l,q,hq,hl,g⟩ := h p hp
  obtain ⟨m,r,hr,hm,z⟩ := e q g
  refine ⟨m,r,hq.trans hr,by omega,?_⟩
  rintro (i|j|k)
  · exact (hq.trans hr).keep (hp i)
  · exact hr.keep (g j)
  exact z k


end QGCT.Quantum.Universal
