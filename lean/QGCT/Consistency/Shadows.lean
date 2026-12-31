module

public import QGCT.Consistency.Block

/-!
# Comparison on an arbitrary subtable

A column may delegate its answers to a program selected by the
right address. It suffices to keep one witness against the diagonal
and to respect all positive answers in that column. Thus arbitrary
conjunctions of the menu reports are also covered.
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

def shadow (F : Set Word) (p : ℕ) (R : Finset (Name d)) :=
  R.filter fun l => ∀ i ∈ R, entry top p i l ∈ F ↔ i ≠ l

theorem linked_shadow (F : Set Word) (p : ℕ) (R : Finset (Name d)) :
    Linked F top p (shadow F p R) := by
  constructor
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact fun h => (h₂ i h₁).mp h rfl
  intro i hi l hl hil _
  exact of_not_not fun hn => hil (((mem_filter.mp hl).2 _ (mem_filter.mp hi).1).mpr hn)

def selected (L : I → Set Word) (p : ℕ) (R : Finset (Name d)) :=
  univ.biUnion fun a => shadow (L a) p R

theorem selected_small (hc : ∀ a, Small (L a) top d p h) (R : Finset (Name d)) :
    (selected L p R).card ≤ Fintype.card I*(2^h-1) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro a _
  have := hc a _ (linked_shadow (L a) p R)
  omega

def Delegates (L : I → Set Word) (p : ℕ) (l : Name d) (f : Word → Bool) :=
  f (entry top p l l) = false →
    ∃ a, entry top p l l ∉ L a ∧
      ∀ i, f (entry top p i l) = true → entry top p i l ∈ L a

omit [Fintype I] in
theorem conjunction (he : ∀ x, f x = true ↔ ∀ a, x ∈ L a) (p : ℕ) (l : Name d) :
    Delegates L p l f := by
  intro hn
  have hh : ¬ ∀ a, entry top p l l ∈ L a := fun h => Bool.false_ne_true (hn.symm.trans
    ((he _).mpr h))
  obtain ⟨a,ha⟩ := not_forall.mp hh
  exact ⟨a,ha,fun _ hf => (he _).mp hf a⟩

omit [Fintype I] in
theorem selector {a : I} (he : ∀ i, f (entry top p i l) = true ↔ entry top p i l ∈ L a) :
    Delegates L p l f := by
  intro hn
  exact ⟨a,fun h => Bool.false_ne_true (hn.symm.trans ((he _).mpr h)),fun i => (he i).mp⟩

theorem uncovered (hd : 2 ≤ d) (hl : l ∈ R) (hn : l ∉ selected L p R)
    (hf : Delegates L p l f) : ∃ i ∈ R, audit f p i l = true := by
  by_contra! he
  have hc (i : Name d) (hi : i ∈ R) : f (entry top p i l) = true ↔ i ≠ l :=
    of_not_not (fun hh => he i hi ((audit_iff f p hd i l).mpr hh))
  obtain ⟨a,ha,ht⟩ := hf (Bool.eq_false_iff.mpr fun h => (hc _ hl).mp h rfl)
  apply hn
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr
    ⟨hl,fun i hi => ⟨fun hh heq => by subst i; exact ha hh,fun h => ht i ((hc _ hi).mpr h)⟩⟩⟩


end Frame

end QGCT.Consistency
