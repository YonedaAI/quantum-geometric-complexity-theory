module

public import QGCT.Spans.Extend

/-!
# Local patterns represented by a linear space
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

abbrev Word (R : Finset (BitString n)) := ↥R → Bool

def snap (R : Finset (BitString n)) (f : BooleanFunction n) : Word R :=
  fun y => f y.val

theorem snap_eq (R : Finset (BitString n)) (f g : BooleanFunction n) :
    snap R f = snap R g ↔ Match R f g := by
  constructor
  · exact fun h x hx => congrFun h ⟨x,hx⟩
  exact fun h => funext fun x => h x.val x.property

def catalog (C : Code n) (R : Finset (BitString n)) : Finset (Word R) :=
  univ.image fun u : C.words => snap R u.val

theorem represented {a : Word R} : a ∈ catalog C R ↔ ∃ f ∈ C.words, snap R f = a := by
  simp [catalog]

theorem realized : snap R f ∈ catalog C R ↔ C.Fits R f := by
  simp only [represented,snap_eq,Match,Code.Fits]

def count (C : Code n) (R : Finset (BitString n)) := (catalog C R).card

theorem positive (C : Code n) (R : Finset (BitString n)) : 0 < count C R :=
  card_pos.mpr ⟨_,realized.mpr (fits_mem R C.zero)⟩

theorem bounded (C : Code n) (R : Finset (BitString n)) : count C R ≤ 2^R.card := by
  simpa [Word,count] using card_le_univ (catalog C R)

theorem contain (R : Finset (BitString n)) (h : C.words ⊆ D.words) :
    catalog C R ⊆ catalog D R := by
  intro a ha
  obtain ⟨f,hf,he⟩ := represented.mp ha
  exact represented.mpr ⟨f,h hf,he⟩

theorem increasing (R : Finset (BitString n)) (h : C.words ⊆ D.words) :
    count C R ≤ count D R := card_le_card (contain R h)

end QGCT.Spans
