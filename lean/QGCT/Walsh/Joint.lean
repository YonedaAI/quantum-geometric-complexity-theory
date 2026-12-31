module

public import QGCT.Walsh.Separation

/-!
# A common rank condition forces reconstruction, query and local consistency costs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open QGCT.Consistency.Panel (checked)
variable {g : Word → Bool} {b : Bool} {E : Finset Word} {A : Board d}
variable (K : Type*) [Field K] [Fintype K] (l : ℕ) [Fact l.Prime] [CharP K l]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]

def Conflicts (g : Word → Bool) (E : Finset Word) (p q : ℕ) (b : Bool)
    (S : Finset (BitString d)) :=
  ∃ X Y Z : BitString d → Word,
    (∀ w ∈ S, Report g E p q b w (X w) (Y w) (Z w)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → List.Disjoint [X i,Y i,Z i] [X j,Y j,Z j])

theorem conflicts {S : Finset (BitString d)} (h : ∀ w ∈ (S : Finset (BitString d)),
      ∃ X Y Z, Report g E p q b w X Y Z) :
    Conflicts g E p q b S := by
  choose! X Y Z hh using h
  exact ⟨X,Y,Z,hh,fun i hi j hj hne => (hh i hi).disjoint (hh j hj) hne⟩

def Genuine (g : Word → Bool) (E : Finset Word) (p q : ℕ) (b : Bool)
    (S : Finset (BitString d)) :=
  ∃ X Y Z : BitString d → Word,
    (∀ w ∈ S, Report g E p q b w (X w) (Y w) (Z w) ∧
      Deletion.Split (X w) (Y w) (Z w) ∧ Y w ≠ Z w ∧
        g (X w) ≠ (g (Y w) || g (Z w))) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → List.Disjoint [X i,Y i,Z i] [X j,Y j,Z j])

theorem joint (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (h : Shortfall A f p q b E.card (2^r)) (hr : 2*2^r ≤ 2^d)
    (he : sameAt f g E (width d p q)) :
    (∃ C : Cloud g (width d p q) (2^r),
        Joint.Pressure K l v u w g (width d p q) (g C.base) r) ∧
      ∃ S : Finset (BitString d), S.card = 2^r ∧
        Conflicts g E p q b S ∧ Genuine (checked g) E p q b S := by
  obtain ⟨C⟩ := many_witnesses h hr he
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (many_reports h)
  refine ⟨⟨C,Joint.pressure K l hv C⟩,S,hc,conflicts (fun _ hy => (simultaneous (hs hy) he).1),?_⟩
  choose! X Y Z hh using fun a ha => (simultaneous (hs (show a ∈ S from ha)) he).2
  exact ⟨X,Y,Z,hh,fun i hi j hj hne => (hh i hi).1.disjoint (hh j hj).1 hne⟩
end QGCT.Walsh
