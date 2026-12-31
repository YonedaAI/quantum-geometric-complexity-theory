module

public import QGCT.Catalog.Interval

/-!
# Changing a bounded number of rows in a truth table

A mask can toggle a constant part of a function by one AND or OR with
a fixed mask indicator. These moves are reversible on that part. Moves
with disjoint masks commute. Single-row toggles generate the entire
Boolean cube.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

abbrev Family (m : ℕ) := Set (Set (BitString m))

def bit (D : Set (BitString m)) : BooleanFunction m := fun x => decide (x ∈ D)

def flip (D : Set (BitString m)) (f : BooleanFunction m) : BooleanFunction m :=
  fun x => if x ∈ D then !f x else f x

def Flat (f : BooleanFunction m) (D : Set (BitString m)) :=
  ∃ b, ∀ x ∈ D, f x = b

def Edge (Q : Family m) (f g : BooleanFunction m) :=
  ∃ D ∈ Q, Flat f D ∧ flip D f = g

/-- The pool contains both polarities of every permitted mask. -/
def Ready (Q : Family m) (B : Pool m) :=
  ∀ D ∈ Q, bit D ∈ B ∧ (fun x => !bit D x) ∈ B

variable {Q : Family m} {B A : Pool m} {D E : Set (BitString m)}
  {f g : BooleanFunction m}

theorem flip_twice (D : Set (BitString m)) (f : BooleanFunction m) :
    flip D (flip D f) = f := by
  funext x
  by_cases h : x ∈ D <;> simp [flip,h]

theorem flip_comm (D E : Set (BitString m)) (f : BooleanFunction m) :
    flip D (flip E f) = flip E (flip D f) := by
  funext x
  by_cases h : x ∈ D <;> by_cases e : x ∈ E <;> simp [flip,h,e]

theorem flat_flip (h : Flat f D) (hd : Disjoint D E) : Flat (flip E f) D := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun x hx => ?_⟩
  simp [flip, Set.disjoint_left.mp hd hx, hb x hx]

theorem loop (hn : ∅ ∈ Q) (f : BooleanFunction m) : Edge Q f f :=
  ⟨∅,hn,⟨false,fun _ h => False.elim h⟩,by funext x; simp [flip]⟩

theorem Edge.reverse (h : Edge Q f g) : Edge Q g f := by
  obtain ⟨D,hD,⟨b,hb⟩,rfl⟩ := h
  exact ⟨D,hD,⟨!b,fun x hx => by simp [flip,hx,hb x hx]⟩,flip_twice _ _⟩

theorem shift_edge (hD : D ∈ Q) (hf : Flat f D) (hd : Disjoint D E) :
    Edge Q (flip E f) (flip E (flip D f)) :=
  ⟨D,hD,flat_flip hf hd,flip_comm _ _ _⟩

theorem Edge.next (h : Edge Q f g) (hb : Ready Q B) (hf : f ∈ B) : Next B g := by
  obtain ⟨D,hD,⟨b,hc⟩,rfl⟩ := h
  obtain ⟨hl,hr⟩ := hb D hD
  cases b
  · have he : (fun x => f x || bit D x) = flip D f := by
      funext x
      by_cases hx : x ∈ D
      · simp [bit,flip,hx,hc x hx]
      simp [bit,flip,hx]
    exact he ▸ Next.or hf hl
  have he : (fun x => f x && !bit D x) = flip D f := by
    funext x
    by_cases hx : x ∈ D
    · simp [bit,flip,hx,hc x hx]
    simp [bit,flip,hx]
  exact he ▸ Next.and hf hr

theorem Ready.mono (h : Ready Q B) (hb : B ⊆ A) : Ready Q A :=
  fun D hD => ⟨hb (h D hD).1,hb (h D hD).2⟩

/-- Connectivity by singleton toggles, phrased as a closure principle. -/
theorem reach (hs : ∀ x, {x} ∈ Q)
    (hz : bit ∅ ∈ A) (h : ∀ {f g}, Edge Q f g → f ∈ A → g ∈ A) :
    ∀ f, f ∈ A := by
  have hall (T : Finset (BitString m)) : bit (T : Set _) ∈ A := by
    induction T using Finset.induction_on with
    | empty => simpa using hz
    | @insert x T hx ih =>
      refine h (f := bit (T : Set _)) ⟨{x},hs x,⟨false,?_⟩,?_⟩ ih
      · intro y hy
        have he : y = x := hy
        simp [bit,he,hx]
      funext y
      by_cases hy : y = x
      · subst y
        simp [bit,flip,hx]
      simp [bit,flip,hy]
  intro f
  let T := {x | f x = true}
  have he : bit (T.toFinset : Set _) = f := by
    funext x
    simp [bit,T]
  exact he ▸ hall T.toFinset

end Moves

end QGCT.Catalog
