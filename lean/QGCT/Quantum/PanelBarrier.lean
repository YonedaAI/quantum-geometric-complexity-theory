module

public import QGCT.Quantum.PanelCost
public import QGCT.Quantum.CommunicationRows

/-!
# The simultaneous local conditions admit linear-size circuits

The same explicit predicate obeys every prescribed local projection and
has maximal exact one-way communication on all data sets disjoint from
the reserved vertices. Its shared size is linear in the input length.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

open QGCT.Quantum.Shield

variable {X : Finset (Fin m)} {r s : Fin 6} {t : Fin 6 → Fin m}

open QGCT.Quantum.Scope

/-- Data which mention at most m - 20 vertices can be tested without
fixing any of the other internal bits, even for a conjunction under an OR. -/
structure Projections (f : BooleanFunction (m*m)) : Prop where
  monotone : Monotone f
  reverse : ∀ x, f (Panel.reverse x) = f x
  ignore : ∀ x y, (∀ v u, u ≠ v → x (edge v u) = y (edge v u)) → f x = f y
  positive : ∀ x, f x = true → Panel.positive m x = true
  project : ∀ (S : Finset (Fin m)) (i j l : Fin (m*m)), i ∈ arcInputs m →
    j ∈ arcInputs m → l ∈ arcInputs m → i ∈ internal S → j ∈ internal S →
    l ∈ internal S → S.card+20 ≤ m →
      ∃ z : BitString (m*m), ∀ x, f (splice S x z) = ((x i && x l) || x j)
  protectedRows : ∀ T z k, (vertices (m:=m) T).card+6*k+26 ≤ m →
    Panels (fun x => f (mix T z x)) (free T) k

structure Tests (f : BooleanFunction (m*m)) : Prop extends Projections f where
  invariant : ∀ (ρ : Equiv.Perm (Fin m)) x, f (x ∘ (Backbone.relabel ρ).symm) = f x

theorem tests (m : ℕ) : Tests (accept m) where
  monotone := accept_monotone m
  reverse := accept_reverse
  ignore := fun _ _ => accept_diagonal
  positive := fun _ => accept_positive
  project := fun _ _ _ _ => project
  protectedRows := fun _ _ _ => restricted _ _
  invariant := accept_invariant

variable {f : BooleanFunction (m*m)} {D : Finset (Fin (m*m))}

theorem Projections.read (h : Projections f) {i}
    (hi : i ∈ arcInputs m) (hx : i ∈ internal X) (hm : X.card+20 ≤ m) :
    ∃ z : BitString (m*m), ∀ x, f (splice X x z) = x i := by
  obtain ⟨z,hz⟩ := h.project X i i i hi hi hi hx hx hx hm
  exact ⟨z,fun x => by rw [hz]; cases x i <;> rfl⟩

/-- Every one of the data bits is independently addressable. -/
theorem Projections.injective (h : Projections f) (hd : D ⊆ arcInputs m)
    (hx : D ⊆ internal X) (hm : X.card+20 ≤ m) :
    Function.Injective (splitRelation D f) := by
  intro d e he
  funext i
  obtain ⟨z,hz⟩ := h.read (hd i.property) (hx i.property) hm
  have hr (a : ↥D → Bool) : splitRelation D f a (fun j => z j.val) = a i := by
    let b (j) := if h : j ∈ D then a ⟨j,h⟩ else z j
    have hs : splice X b z = b := by
      funext j
      by_cases hj : j ∈ internal X
      · simp [splice,hj]
      have nd : j ∉ D := fun h => hj (hx h)
      simp [splice,hj,b,nd]
    change f b = a i
    rw [← hs,hz]
    simp [b,i.property]
  exact (hr d).symm.trans ((congrFun he _).trans (hr e))

theorem Projections.packing {A M B : Type*} [Fintype A] [Fintype M] [Fintype B]
    [DecidableEq M] [DecidableEq B] {P : SplitProtocol D A M B}
    (h : Projections f) (hd : D ⊆ arcInputs m) (hx : D ⊆ internal X)
    (hm : X.card+20 ≤ m) (hP : P.Exact (splitRelation D f)) :
    2 ^ D.card ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using
    hP.row_packing id (h.injective hd hx hm)

theorem barrier (hm : 65536 ≤ m) :
    ∃ (f : BooleanFunction (m*m)) (C : Circuit signature (m*m) 1),
      Tests f ∧ C.Computes interpretation (single f) ∧ C.size ≤ 66*(m*m) ∧
      (∃ x, f x = true ∧ directedHamiltonian m x = false) ∧
      (∃ x, f x = false ∧ directedHamiltonian m x = true) := by
  obtain ⟨C,hc,hs⟩ := small hm
  exact ⟨accept m,C,tests m,hc,hs,false_positive (by omega),false_negative (by omega)⟩

theorem ceiling (hm : 65536 ≤ m) (B : ℕ)
    (h : ∀ f : BooleanFunction (m*m), Tests f → B ≤ complexity interpretation (single f)) :
    B ≤ 66*(m*m) := by
  obtain ⟨C,hc,hs⟩ := small hm
  exact (h _ (tests m)).trans ((complexity_le_of_computes C hc).trans hs)

end QGCT.Quantum.Panel
