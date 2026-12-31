module

public import QGCT.Consistency.Locked

/-!
# Full-input preprocessing with either orientation of its one bit

The designated answer on the rejecting diagonal can be either
Boolean value, and its orientation can be chosen after seeing
the entire common preamble. Every move of a preprocessing machine
is counted using the same binary input as the verifier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

variable {w : Word} {R : Finset (Name d)} {e : Bool}

def Computes (M : MultiTapeTM k Bool Q) (f : Word → Bool) (m T S : ℕ) :=
  ∀ x : Word, x.length = m → M.ComputesInTimeAndSpace x [f x] T S

structure Isolates (f : Word → Bool) (w : Word) (p : ℕ) (R : Finset (Name d)) (e : Bool) :
    Prop where
  diagonal : ∀ i ∈ R, f (entry w p i i) = e
  sound : ∀ i ∈ R, ∀ j ∈ R, f (entry w p i j) = e → f (entry w p j i) = e → i = j

theorem computes (H : Slice M {x | f x = true} m T S) : Computes M f m T S := by
  intro x hx
  have he := H x hx
  cases hu : f x <;> simpa [indicator,hu] using he

variable (H : Isolates f w p R e) (D : Computes M f m T S) (he : w.length + span d p = m)

include H D he in
theorem Isolates.run (i : ↥R) : M.ComputesInTimeAndSpace (entry w p i.val i.val) [e] T S := by
  rw [← H.diagonal _ i.property]
  exact D _ ((Frame.length _ _ _ _).trans he)

include H D he in
theorem Isolates.cross (i l : ↥R) (a : Position d)
    (hs : side a i.val = side a l.val)
    (hc : crossingSeq M (entry w p i.val i.val) T (mark w p a) =
      crossingSeq M (entry w p l.val l.val) T (mark w p a)) : f (entry w p i.val l.val) = e := by
  obtain ⟨h₁,h₂⟩ := (H.run D he i).runFrom_of_le le_rfl
  obtain ⟨h₃,h₄⟩ := (H.run D he l).runFrom_of_le le_rfl
  have hu := cutAndPaste_computes M ((Frame.length w p i.val i.val).trans
    (Frame.length w p l.val l.val).symm) (bounds w p a).1
    (by rw [Frame.length]; exact (bounds w p a).2) h₁ h₂ h₃ h₄ hc
  rw [Frame.splice w p hs] at hu
  exact (List.cons.inj ((D _ ((Frame.length _ _ _ _).trans he)).1.unique hu)).1

def Isolates.snapshots (a : Position d) (i : ↥R) :
    List {s : WorkOutputSnap k Bool Q // SnapshotFits (min S (k*(T+1))) s} :=
  (crossingTimes M (entry w p i.val i.val) T (mark w p a)).map fun t =>
    ⟨_,snapshotFits_runFrom M (H.run D he i) (t+1)⟩

def Isolates.log (a : Position d) (i : ↥R) : List (Symbol k Q T S) :=
  (H.snapshots D he a i).map (encodeSnap _)

theorem Isolates.identifies (a : Position d) :
    Function.Injective (fun i : ↥R => (side a i.val,H.log D he a i)) := by
  intro i l hu
  obtain ⟨hs,hc⟩ := Prod.mk.inj hu
  have hx := List.map_injective_iff.mpr (encodeSnap_injective _) hc
  have ht : crossingSeq M (entry w p i.val i.val) T (mark w p a) =
      crossingSeq M (entry w p l.val l.val) T (mark w p a) := by
    simpa only [snapshots,List.map_map,Function.comp_def,crossingSeq] using
      congrArg (List.map Subtype.val) hx
  exact Subtype.ext (H.sound _ i.property _ l.property
    (H.cross D he i l a hs ht) (H.cross D he l i a hs.symm ht.symm))

def Isolates.deterministic : Coding k Q T S R where
  label := H.log D he
  used i := moveStepCount M (entry w p i.val i.val) T
  identifies := H.identifies D he
  charges := by
    intro i
    have hh := sum_crossingCount_le_moveStepCount M (entry w p i.val i.val) T
      (univ.image (@mark d w p))
    rw [sum_image (injective w p).injOn] at hh
    simpa only [log,snapshots,List.length_map,crossingCount] using hh
  budget i := moveStepCount_le _ _ _

include H he in
theorem Isolates.expensive (hh : 2^h ≤ R.card) :
    8*(h*(h-1)) ≤ price {w | f w = true} m := by
  obtain ⟨k,Q,hQ,M,T,S,hd,hb⟩ := price_le.mp (le_refl (price {w | f w = true} m))
  exact ((H.deterministic (computes hd) he).product hh).trans hb


end Locks

end QGCT.Consistency
