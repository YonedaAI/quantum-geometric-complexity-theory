module

public import QGCT.Cuts.Trace
public import QGCT.Cuts.Ground

/-!
# Adjoining an XOR direction to a space of truth tables
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def extend (C : Code n) (g : BooleanFunction n) : Code n where
  words := C.words ∪ plus g '' C.words
  zero := Or.inl C.zero
  closed := by
    rintro f h (hf|⟨a,ha,rfl⟩) (hh|⟨b,hb,rfl⟩)
    · exact Or.inl (C.closed hf hh)
    · exact Or.inr ⟨_,C.closed hf hb,by funext x; simp [plus,Bool.xor_left_comm]⟩
    · exact Or.inr ⟨_,C.closed ha hh,(plus_assoc _ _ _).symm⟩
    · left
      have he : plus (plus g a) (plus g b) = plus a b := by
        funext x
        simp [plus,Bool.xor_left_comm]
      rw [he]
      exact C.closed ha hb

theorem retain (C : Code n) (g : BooleanFunction n) : C.words ⊆ (extend C g).words :=
  Set.subset_union_left

theorem adjoin (C : Code n) (g : BooleanFunction n) : g ∈ (extend C g).words :=
  Or.inr ⟨_,C.zero,by funext; simp [plus]⟩

theorem inside (h : C.words ⊆ D.words) (hg : g ∈ D.words) :
    (extend C g).words ⊆ D.words := by
  rintro _ (hf|⟨a,ha,rfl⟩)
  · exact h hf
  exact D.closed hg (h ha)

theorem fits_mono (h : C.words ⊆ D.words) (hf : C.Fits R f) : D.Fits R f := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,h hu,he⟩

theorem fits_mem (R : Finset (BitString n)) (hf : f ∈ C.words) : C.Fits R f :=
  ⟨f,hf,fun _ _ => rfl⟩

theorem fits_plus (hf : C.Fits R f) (hg : C.Fits R g) : C.Fits R (plus f g) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hh⟩ := hg
  exact ⟨_,C.closed hu hv,fun x hx => by simp only [plus,he x hx,hh x hx]⟩

def base (C : Code n) := inputs n ∪ C.words

theorem in_base (C : Code n) : inputs n ⊆ base C := Set.subset_union_left

theorem incl (C : Code n) : C.words ⊆ base C := Set.subset_union_right

def groundCode (n : ℕ) : Code n where
  words := {fun _ => false}
  zero := rfl
  closed := by
    rintro f g (rfl : f = _) (rfl : g = _)
    rfl

end QGCT.Spans
