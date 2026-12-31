module

public import QGCT.Consistency.Fault

/-!
# Disjoint suffixes and resistance to edits

Each bad suffix contributes one failed local test. Every query in
that test ends in the same prescribed binary tail. Changing or
erasing a word can therefore spoil at most one of the tests.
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

variable {I : Type} [Fintype I] {tail : I → Formula} {E : Finset Word}

def Separated (tail : I → Formula) :=
  Function.Injective tail ∧ ∀ i i', (encCNF (tail i)).length = (encCNF (tail i')).length

def unbroken (F : Set Word) (k n j m : ℕ) (tail : I → Formula) :=
  univ.filter (fun i => ¬ Broken F k n j m (tail i))

def touched (E : Finset Word) (k n j m : ℕ) (tail : I → Formula) :=
  univ.filter (fun i => ∃ x ∈ E, Band k n j m (tail i) x)

def remains (G : Set Word) (E : Finset Word) (k n j m : ℕ) (tail : I → Formula) :=
  univ.filter (fun i => ∃ x y z, Fault G k n j m (tail i) x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E)

omit [Fintype I] in
theorem Separated.unique (hs : Separated tail) {i i' : I}
    (h : Band k n j m (tail i) x) (h' : Band k n j m (tail i') x) : i = i' := by
  obtain ⟨u,hu⟩ := h.suffix
  obtain ⟨v,hv⟩ := h'.suffix
  exact hs.1 (encCNF.injective (List.append_inj_right' (hu.symm.trans hv) (hs.2 _ _)))

theorem Separated.touched_le (hs : Separated tail) (E : Finset Word) (k n j m : ℕ) :
    (touched E k n j m tail).card ≤ E.card := by
  let D := touched E k n j m tail
  have he (i : ↥D) : ∃ x ∈ E, Band k n j m (tail i.val) x := (mem_filter.mp i.property).2
  choose f hf hb using he
  have hi : Function.Injective f := by
    intro i i' h
    exact Subtype.ext (hs.unique (hb i) (by rw [h]; exact hb i'))
  simpa only [card_univ,Fintype.card_coe] using
    card_le_card_of_injOn f (s := univ) (t := E) (fun i _ => hf i) hi.injOn

theorem Separated.resists (hs : Separated tail) (k n j : ℕ) (he : Edits F G E m) :
    Fintype.card I ≤ (unbroken F k n j m tail).card + E.card +
      (remains G E k n j m tail).card := by
  let A := unbroken F k n j m tail
  let B := touched E k n j m tail
  let C := remains G E k n j m tail
  have h : (univ : Finset I) ⊆ A ∪ B ∪ C := by
    intro i _
    by_cases hi : i ∈ A ∪ B
    · exact mem_union.mpr (Or.inl hi)
    have h₁ : Broken F k n j m (tail i) := by
      by_contra hn
      exact hi (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hn⟩)))
    have h₂ (x) (hx : Band k n j m (tail i) x) : x ∉ E := fun h =>
      hi (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,x,h,hx⟩)))
    obtain ⟨x,y,z,hf⟩ := h₁
    have hx := h₂ x hf.first
    have hy := h₂ y hf.second
    have hz := h₂ z hf.third
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,x,y,z,
      hf.congr (he x hf.first.length hx) (he y hf.second.length hy) (he z hf.third.length hz),
      hx,hy,hz⟩))
  rw [← card_univ]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left (hs.touched_le E k n j m) _)) _))

theorem remains_test {i : I} (hi : i ∈ remains G E k n j m tail)
    (f : Word → Bool) (hf : ∀ w, w ∈ G ↔ f w = true) :
    ∃ x y z, Fault G k n j m (tail i) x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E ∧
      conflict x y z (f x) (f y) (f z) = true := by
  obtain ⟨x,y,z,h,hx,hy,hz⟩ := (mem_filter.mp hi).2
  exact ⟨x,y,z,h,hx,hy,hz,h.executable f hf⟩


end QGCT.Consistency
