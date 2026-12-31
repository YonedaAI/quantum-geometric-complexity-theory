module

public import QGCT.Cycles.Certificate
public import QGCT.Masking.FieldCircuit

/-!
# Exact finite binary encoding of rank certificates
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

namespace Certificate

open Masking
variable {r b : ℕ} {J K : Type*}

abbrev Token (r b : ℕ) :=
  ((Fin r × Fin r) ⊕ (Fin r × Fin r)) ⊕ ((Fin r × Fin b) ⊕ (Fin b × Fin r))

def width (r b : ℕ) := Fintype.card (Token r b)

theorem width_eq (r b : ℕ) : width r b=2*r*r+2*r*b := by
  simp only [width,Token,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

def addr (u : Token r b) : Fin (width r b) := Fintype.equivFin _ u

def nameA (b : ℕ) (i j : Fin r) : Token r b := .inl (.inl (i,j))
def nameB (b : ℕ) (i j : Fin r) : Token r b := .inl (.inr (i,j))
def nameU (i : Fin r) (j : Fin b) : Token r b := .inr (.inl (i,j))
def nameV (i : Fin b) (j : Fin r) : Token r b := .inr (.inr (i,j))

def read {p q : ℕ} (w : BitString (width r b))
    (name : Fin p → Fin q → Token r b) : Rect (ZMod 2) p q :=
  Matrix.of fun i j => bit (w (addr (name i j)))

def pack (A B : Rect (ZMod 2) r r) (U : Rect (ZMod 2) r b)
    (V : Rect (ZMod 2) b r) : BitString (width r b) := fun i =>
  bit.symm (match (Fintype.equivFin (Token r b)).symm i with
    | .inl (.inl (i,j)) => A i j
    | .inl (.inr (i,j)) => B i j
    | .inr (.inl (i,j)) => U i j
    | .inr (.inr (i,j)) => V i j)

variable {M : Set (Fin n) → Prop} {P : BinaryPool (Fin n) (Fin r) J}

def good (P : BinaryPool (Fin n) (Fin r) J) (b : ℕ)
    (x : BitString n) (w : BitString (width r b)) :=
  ∀ ij, Test P x (read w (nameA b)) (read w (nameB b)) (read w nameU) (read w nameV) ij

theorem good_pack (P : BinaryPool (Fin n) (Fin r) J) (x : BitString n)
    (A B : Rect (ZMod 2) r r) (U : Rect (ZMod 2) r b) (V : Rect (ZMod 2) b r) :
    good P b x (pack A B U V) ↔ ∀ ij, Test P x A B U V ij := by
  have ha : read (pack A B U V) (nameA b)=A := by
    ext i j
    simp [read,pack,addr,nameA]
  have hb : read (pack A B U V) (nameB b)=B := by
    ext i j
    simp [read,pack,addr,nameB]
  have hu : read (pack A B U V) nameU=U := by
    ext i j
    simp [read,pack,addr,nameU]
  have hv : read (pack A B U V) nameV=V := by
    ext i j
    simp [read,pack,addr,nameV]
  rw [good,ha,hb,hu,hv]

def verify (P : BinaryPool (Fin n) (Fin r) J) (b : ℕ) : BooleanFunction (n+width r b) :=
  fun z => !(decide (good P b (front n _ z) (back n _ z)))

def predicate (M : Set (Fin n) → Prop) : BooleanFunction n :=
  fun x => decide (M (visible x))

theorem decision_eq (hp : Realizes (ZMod 2) P b M) :
    decision n (width r b) (2^width r b) (verify P b)=predicate M := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decision_iff,predicate,decide_eq_true_eq,universal_iff hp]
  simp only [verify,front_append,back_append,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro h A B U V
    rw [← good_pack]
    exact h _
  intro h w
  exact h _ _ _ _

end Certificate

end Quantified

end Switching

end QGCT.Cycles
