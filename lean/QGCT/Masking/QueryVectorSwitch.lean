module

public import QGCT.Masking.QueryVectorSeed

/-!
# A rare branch with a shared vector of independent control bits
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

def glue (a : BitString n) (z : BitString j) (u : BitString p) :=
  Fin.append a (Fin.append z u)

def old (a : BitString (n+(j+p))) := front n (j+p) a
def aux (a : BitString (n+(j+p))) := front j p (back n (j+p) a)
def tag (a : BitString (n+(j+p))) := back j p (back n (j+p) a)

@[simp] theorem old_glue (a : BitString n) (z : BitString j) (u : BitString p) :
    old (glue a z u) = a := by simp [old,glue]
@[simp] theorem aux_glue (a : BitString n) (z : BitString j) (u : BitString p) :
    aux (glue a z u) = z := by simp [aux,glue]
@[simp] theorem tag_glue (a : BitString n) (z : BitString j) (u : BitString p) :
    tag (glue a z u) = u := by simp [tag,glue]
@[simp] theorem glue_unpack (x : BitString (n+(j+p))) :
    glue (old x) (aux x) (tag x) = x := by simp [glue,old,aux,tag]

@[simp] theorem old_shift (a x : BitString (n+(j+p))) :
    old (shift a x) = shift (old a) (old x) := rfl
@[simp] theorem aux_shift (a x : BitString (n+(j+p))) :
    aux (shift a x) = shift (aux a) (aux x) := rfl
@[simp] theorem tag_shift (a x : BitString (n+(j+p))) :
    tag (shift a x) = shift (tag a) (tag x) := rfl

def hit (u : BitString p) := decide (u = origin p)

variable (J : Encoder n j)

/-- The new j-bit word contributes exactly on the rare branch. The hidden
output is enabled only if every accumulated switch is on. -/
def Encoder.extend (p : ℕ) : Encoder (n+(j+p)) j where
  base x i := J.base (old x) i ^^ (hit (tag x) && aux x i)
  mask x := J.mask (old x) && hit (tag x)
  read x := J.read (old x)
  embed y := glue (J.embed y) (origin j) (origin p)
  read_wire i := by
    rcases J.read_wire i with hh|⟨k,hk⟩
    · exact .inl fun _ => hh _
    exact .inr ⟨Fin.castAdd (j+p) k,fun _ => hk _⟩
  embed_wire i := by
    cases i using Fin.addCases with
    | left i =>
      rcases J.embed_wire i with hh|⟨k,hk⟩
      · exact .inl fun _ => (Fin.append_left ..).trans (hh _)
      exact .inr ⟨k,fun _ => (Fin.append_left ..).trans (hk _)⟩
    | right i =>
      left
      intro x
      cases i using Fin.addCases <;> simp [glue,origin]
  section_id y := by simp [J.section_id]
  active y := by simp [hit,J.active]
  zero y := by funext i; simp [J.zero,origin]

theorem Encoder.same_extend {a b : BitString n} (h : J.Same a b)
    (z t : BitString j) (u : BitString p) :
    (J.extend p).Same (glue a z u) (glue b t u) := by
  intro x
  simp only [extend,old_shift,tag_shift,old_glue,tag_glue,(h (old x)).1,(h (old x)).2,and_self]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
