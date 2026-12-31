module

public import QGCT.Consistency.Linked

/-!
# Deterministic coding on a linked address set

The coding uses the actual deterministic crossing sequences with
their canonical finite-length encoding. The operation count is
bounded by the number of moves of the read-only input head.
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

variable (H : Linked F w p R) (D : Slice M F m T S) (he : w.length + span d p = m)

def Linked.snapshots (a : Position d) (i : ↥R) :
    List {s : WorkOutputSnap k Bool Q // SnapshotFits (min S (k*(T+1))) s} :=
  (crossingTimes M (entry w p i.val i.val) T (mark w p a)).map fun t =>
    ⟨_,snapshotFits_runFrom M (H.run D he i) (t+1)⟩

def Linked.log (a : Position d) (i : ↥R) : List (Symbol k Q T S) :=
  (H.snapshots D he a i).map (encodeSnap _)

theorem Linked.identifies (a : Position d) :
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

def Linked.deterministic : Coding k Q T S R where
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

include D he in
theorem sparse [Finite Q] (hb : costBits k Q T S*T < 8*(h*(h-1))) :
    Small F w d p h :=
  fun _ H => lt_of_not_ge fun hh => hb.not_ge ((H.deterministic D he).product hh)

include he in
theorem price_small (hb : price F m < 8*(h*(h-1))) : Small F w d p h := by
  obtain ⟨k,Q,hQ,M,T,S,hd,hc⟩ := price_le.mp (le_refl (price F m))
  exact sparse hd he (hc.trans_lt hb)


end Frame

end QGCT.Consistency
