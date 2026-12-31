module

public import QGCT.Consistency.Cursors

/-!
# Retaining the ordinary snapshot budget with arbitrary output tapes

A record consists of the final output, one K-bit cursor per
boundary, and one canonical symbol for each actual crossing.
The moving output tape need only be a prefix of the final one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {c c' : ℕ} {V : Fin c → WorkOutputSnap k Bool Q}
  {W : Fin c' → WorkOutputSnap k Bool Q} {out : Word}

def progress (V : Fin c → WorkOutputSnap k Bool Q) (i : Fin c) := (V i).output.length

def flagged (v : WorkOutputSnap k Bool Q) (a : Bool) : WorkOutputSnap k Bool Q :=
  {v with output := [a]}

structure Valid (V : Fin c → WorkOutputSnap k Bool Q) (out : Word) (K S : ℕ) : Prop where
  growing : Monotone (progress V)
  extendsTo : ∀ i, (V i).output <+: out
  short : out.length ≤ K
  fits : ∀ i a, SnapshotFits S (flagged (V i) a)

theorem Valid.bound (H : Valid V out K S) (i : Fin c) : progress V i ≤ K :=
  (H.extendsTo i).length_le.trans H.short

def Valid.frame (H : Valid V out K S) (i : Fin c) : CanonicalSnapshot k Q S :=
  encodeSnap S ⟨flagged (V i) (pulse K (progress V) i), H.fits _ _⟩

def Valid.log (H : Valid V out K S) : List (CanonicalSnapshot k Q S) := List.ofFn H.frame

theorem Valid.length (H : Valid V out K S) : H.log.length = c := by simp [log]

theorem Valid.equal (H : Valid V out K S) (D : Valid W out K S)
    (hl : cursor K (progress V) = cursor K (progress W)) (hh : H.log = D.log) :
    List.ofFn V = List.ofFn W := by
  have he : c = c' := H.length.symm.trans ((congrArg List.length hh).trans D.length)
  subst c'
  have he := List.ofFn_injective hh
  have hi (i : Fin c) :
      flagged (V i) (pulse K (progress V) i) = flagged (W i) (pulse K (progress W) i) :=
    congrArg Subtype.val ((encodeSnap_injective _) (congrFun he i))
  have hp : pulse K (progress V) = pulse K (progress W) := by
    funext i
    exact (List.cons.inj (congrArg WorkOutputSnap.output (hi i))).1
  have hc := synchronize H.growing D.growing H.bound D.bound hl hp
  apply congrArg List.ofFn
  funext i
  have hw : (V i).output = (W i).output :=
    (List.prefix_of_prefix_length_le (H.extendsTo i) (D.extendsTo i)
      (congrFun hc i).le).eq_of_length (congrFun hc i)
  have hs := congrArg WorkOutputSnap.state (hi i)
  have ht := congrArg WorkOutputSnap.workTapePos (hi i)
  have hm := congrArg WorkOutputSnap.workTapes (hi i)
  exact WorkOutputSnap.ext hs hw ht hm

end QGCT.Consistency.Messages
