module

public import QGCT.Quantum.UniversalOverlay

/-!
# Availability of Boolean signals under extensions of a straight-line program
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

abbrev Signal (n : ℕ) := BitString n → Bool

def Available (p : Program signature n k) (a : Signal n) :=
  ∃ w : Wire n k, ∀ x, p.trace interpretation x w = a x

def Produces (p : Program signature n k) (F : X → Signal n) := ∀ i, Available p (F i)

/-- Literal extension by appending gates. -/
inductive Extends (p : Program signature n k) : {l : ℕ} → Program signature n l → Prop where
  | refl : Extends p p
  | step {l : ℕ} {q : Program signature n l} (h : Extends p q) (line : Line signature n l) :
    Extends p (q.gate line)

lemma Extends.trans (h : Extends p q) (e : Extends q r) : Extends p r := by
  induction e with
  | refl => exact h
  | step _ line ih => exact ih.step line

lemma Available.next {a : Signal n} (h : Available p a) (line : Line signature n k) :
    Available (p.gate line) a := by
  obtain ⟨w,e⟩ := h
  exact ⟨w.castSucc,fun x => (Program.trace_gate_castSucc _ _ _ _ _).trans (e x)⟩

lemma Extends.keep (h : Extends p q) {a : Signal n} (e : Available p a) : Available q a := by
  induction h with
  | refl => exact e
  | step _ line ih => exact ih.next line

lemma Extends.retains (h : Extends p q) {F : X → Signal n} (he : Produces p F) :
    Produces q F := fun i => h.keep (he i)

def Build (F : X → Signal n) (G : Y → Signal n) (s : ℕ) :=
  ∀ ⦃k : ℕ⦄ (p : Program signature n k), Produces p F →
    ∃ l, ∃ q : Program signature n l, Extends p q ∧ l ≤ k+s ∧ Produces q G

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}

lemma Build.mono (h : Build F G d) (hs : d ≤ s) : Build F G s := by
  intro k p hp
  obtain ⟨l,q,e,hq,g⟩ := h p hp
  exact ⟨l,q,e,by omega,g⟩

lemma Build.trans (h : Build F G d) (e : Build G H s) : Build F H (d+s) := by
  intro k p hp
  obtain ⟨l,q,hq,hl,g⟩ := h p hp
  obtain ⟨m,r,hr,hm,z⟩ := e q g
  exact ⟨m,r,hq.trans hr,by omega,z⟩

lemma Build.sub (h : Build F G d) (φ : Z → Y) : Build F (G ∘ φ) d := by
  intro k p hp
  obtain ⟨l,q,hq,hl,g⟩ := h p hp
  exact ⟨l,q,hq,hl,fun i => g (φ i)⟩


end QGCT.Quantum.Universal
