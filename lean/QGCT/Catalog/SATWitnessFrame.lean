module

public import QGCT.Catalog.SATWitnessBound
public import QGCT.Catalog.SATLookup

/-!
# Framed SAT and witness pairs

The verifier receives CSLib's pair encoding. The SAT word is tagged
bit by bit and followed by a delimiter and the witness. Each old
middle cut becomes a new cut at twice the original index.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

def tag (x : List Bool) := x.flatMap (fun b => [true,b])

theorem tag_length (x : List Bool) : (tag x).length = 2*x.length := by
  have hh := length_delimit x
  simp only [delimit,List.length_append,List.length_singleton] at hh
  unfold tag
  omega

def pair (p q : ℕ) (w : List Bool) (z : Point d) :=
  encProd encBits encBits (input p q z,w)

theorem pair_length (w : List Bool) (z : Point d) :
    (pair p q w z).length = 2*Parity.length d p q + 1 + w.length := by
  change (delimit (input p q z) ++ w).length = _
  rw [List.length_append,length_delimit,input,word_length]

def wall (d : ℕ) (i : Mark p q) := 2*Parity.cut d i

theorem wall_pos (d : ℕ) (i : Mark p q) : 1 ≤ wall d i := by
  have h := (Parity.inside d i).1
  unfold wall
  omega

theorem wall_inj (d : ℕ) : Function.Injective (@wall p q d) :=
  fun _ _ h => Parity.cut_inj d (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)

theorem frame (w : List Bool) (z : Point d) (i : Mark p q) :
    pair p q w z = tag (Parity.first z.1 i) ++ (delimit (lastPart z.2 i) ++ w) := by
  change delimit (word p q z.1 z.2) ++ w = _
  rw [← Parity.split z.1 z.2 i]
  simp only [delimit,tag,List.flatMap_append,List.append_assoc]

theorem first_size (x : BitString d) (i : Mark p q) :
    (tag (Parity.first x i)).length = wall d i := by rw [tag_length,Parity.first_length,wall]

theorem take_pair (w : List Bool) (z : Point d) (i : Mark p q) :
    (pair p q w z).take (wall d i) = tag (Parity.first z.1 i) := by
  rw [frame w z i,List.take_left' (first_size _ _)]

theorem drop_pair (w : List Bool) (z : Point d) (i : Mark p q) :
    (pair p q w z).drop (wall d i) = delimit (lastPart z.2 i) ++ w := by
  rw [frame w z i,List.drop_left' (first_size _ _)]

theorem left (w : List Bool) (x y : Point d) (i : Mark p q) :
    Trail.Face (wall d i) true (pair p q w x) (pair p q w (x.1,y.2)) :=
  Trail.from_left (by rw [pair_length,pair_length]) (by rw [take_pair,take_pair])

theorem right (w : List Bool) (x y : Point d) (i : Mark p q) :
    Trail.Face (wall d i) false (pair p q w y) (pair p q w (x.1,y.2)) :=
  Trail.from_right (by rw [pair_length,pair_length]) (by rw [drop_pair,drop_pair])


end Witness

end QGCT.Catalog.Split
