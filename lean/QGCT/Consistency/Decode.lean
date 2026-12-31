module

public import QGCT.Consistency.Positions

/-!
# Closed binary fragments for the actual SAT decoder

Only completed outer frames can be concatenated without boundary
effects. Inside such a frame every bit string is decoded by the
original literal convention, including incomplete inner frames.
A structurally recursive version of the frame list is convenient
for checking the constant-size words below by kernel reduction.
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

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


def Closed (x : Word) (φ : Formula) := ∀ z, formula (x ++ z) = φ ++ formula z

theorem Closed.read (h : Closed x φ) : formula x = φ := by
  have he : formula [] = [] := by rw [parse,frames_nil,List.map_nil]
  simpa [he] using h []

theorem Closed.append (h : Closed x φ) (g : Closed y ψ) : Closed (x ++ y) (φ ++ ψ) := by
  intro z
  rw [List.append_assoc,h _,g _,List.append_assoc]

theorem Closed.canonical (φ : Formula) : Closed (encCNF φ) φ := Relay.read_prefix φ

theorem Closed.single (x : Word) : Closed (delimit x) [clause x] := by
  intro z
  rw [parse,frames_delimit_append,List.map_cons,parse]
  rfl

def scanFuel : ℕ → Word → List Word
  | 0,_ => []
  | _+1,[] => []
  | k+1,b::x => undelimit (b::x) :: scanFuel k (dropDelimited (b::x))

def scan (x : Word) := scanFuel x.length x

theorem scan_eq (x : Word) : scan x = frames x := by
  suffices hh : ∀ k (z : Word), z.length ≤ k → scanFuel k z = frames z from hh _ _ le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz
    have : z = [] := by simpa using hz
    rw [this,scanFuel,frames_nil]
  | succ k ih =>
    rintro (_|⟨b,z⟩) hz
    · rw [scanFuel,frames_nil]
    rw [scanFuel,First.frames_cons,ih _ (Nat.le_of_lt_succ
      ((length_dropDelimited_lt (by simp : b::z ≠ [])).trans_le hz))]

def raw (x : Word) : Formula := (scan x).map (fun y => (scan y).map lit)

theorem closed (h : (scan x).flatMap delimit = x) : Closed x (raw x) := by
  have hh (ys : List Word) : Closed (ys.flatMap delimit)
      (ys.map (fun y => (scan y).map lit)) := by
    induction ys with
    | nil =>
      intro z
      simp
    | cons y ys ih =>
      rw [List.flatMap_cons,List.map_cons,scan_eq]
      exact (Closed.single y).append ih
  have hg := hh (scan x)
  rw [h] at hg
  exact hg

end Window

end Locks

end QGCT.Consistency
