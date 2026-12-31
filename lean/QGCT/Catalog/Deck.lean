module

public import QGCT.Catalog.Interval

/-!
# Disjoint libraries from a family of binary selectors

A selector is one gate on a designated starting library. Every pair of selectors
can take arbitrary joint values independently of a reserve of helper
bits. A nonempty subset of the reserve is assigned to each selector,
with distinct subsets for distinct selectors.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Deck

variable {I : Type} {A B : Pool m}

/-- The largest needed part of an allowed library can be taken to be
an actual full available pool. -/
theorem core (hi : inputs m ⊆ B) :
    ∃ A : Pool m, A ⊆ B ∧ Internal A ∧ ClosedInside B A := by
  let D := {A : Pool m | A ⊆ B ∧ Internal A}
  have hn : D.Nonempty :=
    ⟨inputs m,hi,Set.Subset.rfl,fun _ h => h.input⟩
  obtain ⟨A,⟨ha,hb⟩,hmax⟩ := D.toFinite.exists_maximal hn
  refine ⟨A,ha,hb,hb.1,?_⟩
  intro f hf hx
  have hu : insert f A ∈ D := ⟨Set.insert_subset hf ha,(hb.insert_iff f).mpr hx⟩
  exact hmax hu (Set.subset_insert _ _) (Set.mem_insert _ _)

structure Frame (m : ℕ) (I : Type) where
  sel : I → BooleanFunction m
  start : I → Pool m
  ready (a : I) (A : Pool m) : ClosedInside (start a) A → Next A (sel a)
  reserve : Set (Fin m)
  code : I → Set (Fin m)
  reserved (a : I) : code a ⊆ reserve
  active (a : I) : (code a).Nonempty
  separate : Function.Injective code
  stable (a : I) (x y : BitString m) :
    (∀ i ∉ reserve, x i = y i) → sel a x = sel a y
  mix {a z : I} (hne : a ≠ z) (b c : Bool) (w : BitString m) :
    ∃ x : BitString m, sel a x = b ∧ sel z x = c ∧ ∀ i ∈ reserve, x i = w i

variable (F : Frame m I) {a z : I} {f g : BooleanFunction m}

/-- True rows meet both halves of all other selectors. -/
def Rich (a : I) (f : BooleanFunction m) : Prop :=
  ∀ z, a ≠ z → ∀ c, ∃ x : BitString m, F.sel z x = c ∧ f x = true

/-- Exactly which reserve bits have fixed values on the true rows. -/
def fixed (f : BooleanFunction m) : Set (Fin m) :=
  {i | i ∈ F.reserve ∧ ∃ b, ∀ x, f x = true → x i = b}

def Half (a : I) (b : Bool) (f : BooleanFunction m) :=
  ∀ x, f x = true → F.sel a x = b

def Label (a : I) (f : BooleanFunction m) :=
  (∃ b, Half F a b f) ∧ (Rich F a f ∨ fixed F f = F.code a)

def regular (a : I) : Pool m :=
  inputs m ∪ {f | Label F a f ∨ Label F a (fun x => !f x)}

def allowed (a : I) : Pool m := regular F a ∪ F.start a

def Separate := ∀ a z : I, a ≠ z → allowed F a ∩ allowed F z = inputs m

theorem rich_mono (hf : Rich F a f) (hfg : ∀ x, f x = true → g x = true) : Rich F a g := by
  intro z hz c
  obtain ⟨x,hx,he⟩ := hf z hz c
  exact ⟨x,hx,hfg _ he⟩

theorem rich_half (hne : a ≠ z) (hf : Rich F a f) {b : Bool}
    (hg : Half F z b f) : False := by
  obtain ⟨x,hx,hu⟩ := hf z hne (!b)
  have := hg _ hu
  simp [hx] at this

theorem same_sign (hne : a ≠ z) (ha : Label F a f) (hz : Label F z f) : False := by
  obtain ⟨⟨b,hb⟩,hu|hu⟩ := ha
  · exact rich_half F hne hu hz.1.choose_spec
  rcases hz.2 with hv|hv
  · exact rich_half F hne.symm hv hb
  exact hne (F.separate (hu.symm.trans hv))

theorem opposite_sign (hne : a ≠ z) (ha : Label F a f)
    (hz : Label F z (fun x => !f x)) : False := by
  obtain ⟨b,hb⟩ := ha.1
  obtain ⟨c,hc⟩ := hz.1
  obtain ⟨x,hx,hy,_⟩ := F.mix hne (!b) (!c) (fun _ => false)
  cases he : f x with
  | true => have := hb x he; simp [hx] at this
  | false => have := hc x (by simp [he]); simp [hy] at this

theorem disjoint (hne : a ≠ z) : regular F a ∩ regular F z = inputs m := by
  refine Set.Subset.antisymm ?_ (fun _ h => ⟨Or.inl h,Or.inl h⟩)
  rintro f ⟨hf,hg⟩
  rcases hf with hf|hu|hu
  · exact hf
  · rcases hg with hg|hv|hv
    · exact hg
    · exact (same_sign F hne hu hv).elim
    exact (opposite_sign F hne hu hv).elim
  rcases hg with hg|hv|hv
  · exact hg
  · exact (opposite_sign F hne.symm hv hu).elim
  exact (same_sign F hne hu hv).elim

theorem separate_of_start
    (h : ∀ a z : I, a ≠ z → ∀ f ∈ F.start a, f ∈ allowed F z → f ∈ inputs m) :
    Separate F := by
  intro a z hne
  refine Set.Subset.antisymm ?_ (fun _ hv => ⟨Or.inl (Or.inl hv),Or.inl (Or.inl hv)⟩)
  rintro f ⟨hu,hw⟩
  rcases hu with hu|hu
  · rcases hw with hw|hw
    · rw [← disjoint F hne]
      exact ⟨hu,hw⟩
    exact h z a hne.symm f hw (Or.inl hu)
  exact h a z hne f hu hw

theorem library (a : I) :
    ∃ A : Pool m, A ⊆ allowed F a ∧ Internal A ∧ ClosedInside (allowed F a) A :=
  core (fun _ h => Or.inl (Or.inl h))

theorem include_sign (h : ClosedInside (allowed F a) A)
    (hf : Label F a f) (hy : Next A f) : f ∈ A := h.step (Or.inl (Or.inr (Or.inl hf))) hy

theorem include_neg (h : ClosedInside (allowed F a) A)
    (hf : Label F a f) (hy : Next A (fun x => !f x)) : (fun x => !f x) ∈ A := by
  apply h.step _ hy
  exact Or.inl (Or.inr (Or.inr (by simpa using hf)))

end Deck

end QGCT.Catalog
