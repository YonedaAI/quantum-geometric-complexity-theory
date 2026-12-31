module

public import QGCT.Consistency.Degree

/-!
# A graph condition for paired local tests

The candidate need only reject each selected diagonal and accept
at least one orientation of every selected off-diagonal pair. For
nondeterministic rejection, time and space bounds are used on one
accepting branch per selected diagonal.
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

structure Linked (F : Set Word) (w : Word) (p : ℕ) (R : Finset (Name d)) : Prop where
  rejected : ∀ i ∈ R, entry w p i i ∉ F
  sound : ∀ i ∈ R, ∀ l ∈ R, entry w p i l ∉ F → entry w p l i ∉ F → i = l

def Small (F : Set Word) (w : Word) (d p h : ℕ) :=
  ∀ R : Finset (Name d), Linked F w p R → R.card < 2^h

variable (H : Linked F w p R)

def Linked.branches (H : Linked F w p R) (B : Paths.Supports N Fᶜ m T S)
    (he : w.length + span d p = m) (i : ↥R) : Paths.Record N (entry w p i.val i.val) T S :=
  ((B _ ((length _ _ _ _).trans he)).1 (H.rejected _ i.property)).record

def Linked.nondeterministic (H : Linked F w p R) (B : Paths.Supports N Fᶜ m T S)
    (he : w.length + span d p = m) : Coding k Q T S R where
  label a i := (H.branches B he i).label (mark w p a)
  used i := (H.branches B he i).steps
  identifies := by
    intro a i l hh
    obtain ⟨hs,hc⟩ := Prod.mk.inj hh
    exact Subtype.ext (H.sound _ i.property _ l.property
      ((B _ ((length _ _ _ _).trans he)).2
        (mixed hs (H.branches B he i) (H.branches B he l) hc))
      ((B _ ((length _ _ _ _).trans he)).2
        (mixed hs.symm (H.branches B he l) (H.branches B he i) hc.symm)))
  charges i := (H.branches B he i).crossings (injective w p)
  budget i := (H.branches B he i).steps_le

theorem sparse_branches [Finite Q] (B : Paths.Supports N Fᶜ m T S)
    (he : w.length + span d p = m) (hb : costBits k Q T S*T < 8*(h*(h-1))) :
    Small F w d p h :=
  fun _ H => lt_of_not_ge fun hh => hb.not_ge ((H.nondeterministic B he).product hh)

variable (D : Slice M F m T S) (he : w.length + span d p = m)

include H D he

theorem Linked.run (i : ↥R) : M.ComputesInTimeAndSpace (entry w p i.val i.val) [false] T S := by
  simpa [indicator,H.rejected _ i.property] using D _ ((length w p i.val i.val).trans he)

theorem Linked.cross (i l : ↥R) (a : Position d)
    (hs : side a i.val = side a l.val)
    (hc : crossingSeq M (entry w p i.val i.val) T (mark w p a) =
      crossingSeq M (entry w p l.val l.val) T (mark w p a)) : entry w p i.val l.val ∉ F := by
  obtain ⟨h₁,h₂⟩ := (H.run D he i).runFrom_of_le le_rfl
  obtain ⟨h₃,h₄⟩ := (H.run D he l).runFrom_of_le le_rfl
  have hu := cutAndPaste_computes M ((length w p i.val i.val).trans
    (length w p l.val l.val).symm) (bounds w p a).1
    (by rw [length]; exact (bounds w p a).2) h₁ h₂ h₃ h₄ hc
  rw [splice w p hs] at hu
  intro hh
  have hw := (D _ ((length w p i.val l.val).trans he)).1.unique hu
  simp [indicator,hh] at hw


end Frame

end QGCT.Consistency
