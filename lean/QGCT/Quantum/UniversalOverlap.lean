module

public import QGCT.Quantum.UniversalEncoder

/-!
# Ensuring intersecting supports for every two distinct input pairs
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

/-- Every two nonempty input differences change a common observed bit. -/
def Intersects (F : X → Signal n) :=
  ∀ x y u v, x ≠ y → u ≠ v → ∃ i, F i x ≠ F i y ∧ F i u ≠ F i v

def check (G : Y → Signal n) (p : Z → Y × Y) (j : Z) :=
  plus (G (p j).1) (G (p j).2)

def augment (G : Y → Signal n) (p : Z → Y × Y) := Sum.elim G (check G p)

lemma build_check [Fintype Z] (G : Y → Signal n) (p : Z → Y × Y) :
    Build G (augment G p) (4*Fintype.card Z) := by
  have hc : Build G (check G p) (∑ _ : Z, 4) := by
    apply build_all
    intro i k q hq
    obtain ⟨r,e,hr⟩ := add_gate (hq (p i).1) (hq (p i).2)
    exact ⟨_,r,e,le_rfl,hr⟩
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at hc
  intro k q hq
  obtain ⟨l,r,e,hl,hr⟩ := hc q hq
  refine ⟨l,r,e,hl,?_⟩
  rintro (i|j)
  · exact e.keep (hq i)
  exact hr j

lemma plus_left (h : a x ≠ a y) (e : b x = b y) : plus a b x ≠ plus a b y := by
  rw [plus,plus,e]
  exact mt Bool.xor_left_inj.mp h

lemma plus_right (h : b x ≠ b y) (e : a x = a y) : plus a b x ≠ plus a b y := by
  rw [plus,plus,e]
  exact mt Bool.xor_right_inj.mp h

variable [Fintype Y]

lemma overlap (p : Fin (trials d (Fintype.card Y)) → Y × Y) (hp : Hits d p)
    (hl : ∀ x y, x ≠ y → Fintype.card Y ≤ d*(diff G x y).card) :
    Intersects (augment G p) := by
  intro x y u v hx hu
  by_cases h : ∃ i, G i x ≠ G i y ∧ G i u ≠ G i v
  · obtain ⟨i,he⟩ := h
    exact ⟨.inl i,he⟩
  obtain ⟨j,hj,hj'⟩ := hp _ _ (hl _ _ hx) (hl _ _ hu)
  have h₁ := (mem_filter.mp hj).2
  have h₂ := (mem_filter.mp hj').2
  have e₁ : G (p j).1 u = G (p j).1 v := by_contra fun e => h ⟨_,h₁,e⟩
  have e₂ : G (p j).2 x = G (p j).2 y := by_contra fun e => h ⟨_,e,h₂⟩
  exact ⟨.inr j,plus_left h₁ e₂,plus_right h₂ e₁⟩


end QGCT.Quantum.Universal
