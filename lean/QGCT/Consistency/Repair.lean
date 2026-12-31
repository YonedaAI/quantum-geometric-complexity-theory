module

public import QGCT.Consistency.Shadows

/-!
# One surviving local conflict in every uncovered column

A word edit can touch only one of the disjoint observation blocks.
The common surviving columns can be selected before the reports
are combined or before any shorter answers are supplied.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

variable {I : Type*} [Fintype I] {L : I → Set Word} {f : Word → Bool} {E : Finset Word}

def damaged (E : Finset Word) (p : ℕ) (R : Finset (Name d)) :=
  R.filter fun l => ∃ i : Name d, ∃ x ∈ E, x ∈ block p i l

theorem damaged_le (E : Finset Word) (p : ℕ) (R : Finset (Name d)) :
    (damaged E p R).card ≤ E.card := by
  let D := damaged E p R
  have h (l : ↥D) : ∃ i : Name d, ∃ x ∈ E, x ∈ block p i l.val :=
    (mem_filter.mp l.property).2
  choose i x hx hb using h
  have hi : Function.Injective x := by
    intro l l' he
    by_contra hn
    have hh : (i l,l.val) ≠ (i l',l'.val) := fun e => hn (Subtype.ext (Prod.mk.inj e).2)
    exact block_disjoint hh (hb l) (by rw [he]; exact hb l')
  simpa only [card_univ,Fintype.card_coe] using
    card_le_card_of_injOn x (s := univ) (t := E) (fun l _ => hx l) hi.injOn

def survives (L : I → Set Word) (E : Finset Word) (p : ℕ) (R : Finset (Name d)) :=
  R \ (selected L p R ∪ damaged E p R)

theorem survives_many (hc : ∀ a, Small (L a) top d p h) (E : Finset Word)
    (R : Finset (Name d)) :
    R.card ≤ Fintype.card I*(2^h-1) + E.card + (survives L E p R).card := by
  have hs := (card_union_le _ _).trans (Nat.add_le_add (selected_small hc R) (damaged_le E p R))
  have hu := card_le_card (show R ⊆ selected L p R ∪ damaged E p R ∪ survives L E p R by
    intro l hl
    by_cases hh : l ∈ selected L p R ∪ damaged E p R
    · exact mem_union.mpr (Or.inl hh)
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hl,hh⟩)))
  exact hu.trans ((card_union_le _ _).trans (Nat.add_le_add_right hs _))

theorem untouched (hl : l ∈ survives L E p R) (hx : x ∈ block p i l) : x ∉ E :=
  fun h => (mem_sdiff.mp hl).2 (mem_union.mpr (Or.inr
    (mem_filter.mpr ⟨(mem_sdiff.mp hl).1,i,x,h,hx⟩)))

def Reports (L : I → Set Word) (E : Finset Word) (p : ℕ) (l : Name d) (f : Word → Bool) :=
  ∃ g, Delegates L p l g ∧ ∀ i, entry top p i l ∉ E → g (entry top p i l) = f (entry top p i l)

structure Failing (f : Word → Bool) (E : Finset Word) (p : ℕ) (i l : Name d) : Prop where
  free : ∀ x ∈ block p i l, x ∉ E
  calibrated : audit f p i l = true
  raw : ∃ x ∈ block p i l, ∃ y ∈ block p i l, ∃ z ∈ block p i l,
    conflict x y z (f x) (f y) (f z) = true

theorem trigger (hd : 2 ≤ d) (hl : l ∈ survives L E p R) (hf : Reports L E p l f) :
    ∃ i ∈ R, Failing f E p i l := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨i,hi,ha⟩ := uncovered hd (mem_sdiff.mp hl).1
    (fun hu => (mem_sdiff.mp hl).2 (mem_union.mpr (Or.inl hu))) hg
  have hh : audit f p i l = true := by
    rw [audit,← he i (untouched hl (by simp [block] : entry top p i l ∈ block p i l))]
    exact ha
  exact ⟨i,hi,fun _ hx => untouched hl hx,hh,raw f hh⟩

theorem common (hd : 2 ≤ d) (hc : ∀ a, Small (L a) top d p h) (E : Finset Word)
    (R : Finset (Name d)) :
    ∃ V ⊆ R, R.card ≤ Fintype.card I*(2^h-1) + E.card + V.card ∧
      ∀ l ∈ V, ∀ f, Reports L E p l f → ∃ i ∈ R, Failing f E p i l :=
  ⟨survives L E p R,sdiff_subset,survives_many hc E R,fun _ hl _ hf => trigger hd hl hf⟩


end Frame

end QGCT.Consistency
