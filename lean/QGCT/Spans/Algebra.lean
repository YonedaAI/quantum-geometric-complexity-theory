module

public import QGCT.Spans.Maximum

/-!
# A separating Boolean algebra contains every pattern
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

def bitAnd (f g : BooleanFunction n) : BooleanFunction n := fun x => f x && g x

def unit (n : ℕ) : BooleanFunction n := fun _ => true

def Stable (C : Code n) (R : Finset (BitString n)) :=
  ∀ x y : C.words, C.Fits R (bitAnd x.val y.val)

theorem intersection (h : Stable C R) (hf : C.Fits R f) (hg : C.Fits R g) :
    C.Fits R (bitAnd f g) := by
  obtain ⟨x,hx,he⟩ := hf
  obtain ⟨y,hy,hh⟩ := hg
  obtain ⟨z,hz,ht⟩ := h ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨z,hz,fun a ha => by
    simpa only [bitAnd,he a ha,hh a ha] using ht a ha⟩

def partialPoint (x : BitString n) (A : Finset (Fin n)) : BooleanFunction n :=
  fun y => decide (∀ i ∈ A, y i = x i)

theorem partial_fits (h : Stable C R) (ht : C.Fits R (unit n))
    (hv : ∀ i, C.Fits R (lit i)) (x : BitString n) (A : Finset (Fin n)) :
    C.Fits R (partialPoint x A) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [show partialPoint x ∅ = unit n by funext; simp [partialPoint,unit]]
    exact ht
  | @insert i A _ ih =>
    let g := if x i then lit i else plus (lit i) (unit n)
    have hg : C.Fits R g := by
      unfold g
      split
      · exact hv i
      exact fits_plus (hv i) ht
    have he : partialPoint x (insert i A) = bitAnd g (partialPoint x A) := by
      funext y
      cases hx : x i <;> cases hy : y i <;>
        simp [partialPoint,g,hx,hy,lit,plus,unit,bitAnd]
    rw [he]
    exact intersection h hg ih

theorem algebra_full (h : Stable C R) (ht : C.Fits R (unit n))
    (hv : ∀ i, C.Fits R (lit i)) : C.Full R := by
  have hd (x : BitString n) : C.Fits R (flag {x}) := by
    have he : flag {x} = partialPoint x univ := by
      funext y
      simp [flag,partialPoint,funext_iff]
    rw [he]
    exact partial_fits h ht hv x univ
  have all (B : Finset (BitString n)) : C.Fits R (flag B) := by
    induction B using Finset.induction_on with
    | empty =>
      rw [show flag (∅ : Finset (BitString n)) = (fun _ => false) by funext; simp [flag]]
      exact fits_mem R C.zero
    | @insert x B hx ih =>
      have he : flag (insert x B) = plus (flag {x}) (flag B) := by
        funext y
        by_cases hy : y = x
        · simp [flag,plus,hy,hx]
        simp [flag,plus,hy]
      rw [he]
      exact fits_plus (hd _) ih
  intro f
  have hh : f = flag (univ.filter fun y => f y) := by funext y; simp [flag]
  exact hh.symm ▸ all _

theorem complete_paid (r : Row n) (h : C.Full r.points) : unpaid r C = 0 := by
  refine le_antisymm (sub_nonpos.mpr (covers r ?_)) (unpaid_pos r C)
  intro f _
  obtain ⟨u,hu,he⟩ := h f
  exact ⟨u,incl C hu,fun x hx => (he x hx).symm⟩

end QGCT.Spans
