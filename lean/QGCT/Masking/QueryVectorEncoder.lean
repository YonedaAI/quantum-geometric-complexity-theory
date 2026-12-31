module

public import QGCT.Masking.QuerySignalUniversal

/-!
# Synchronous interpolation of whole output vectors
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

/-- Each hidden table maps j input bits to j output bits. -/
abbrev Payload (j : ℕ) := BitString j → BitString j

/-- A single read map, switch and coordinate face shared by all output bits. -/
structure Encoder (n j : ℕ) where
  base : BitString n → BitString j
  mask : BooleanFunction n
  read : BitString n → BitString j
  embed : BitString j → BitString n
  read_wire : Wiring read
  embed_wire : Wiring embed
  section_id : ∀ y, read (embed y) = y
  active : ∀ y, mask (embed y) = true
  zero : ∀ y, base (embed y) = origin j

variable (J : Encoder n j)

def Encoder.wire (i : Fin j) : Template n j where
  base x := J.base x i
  mask := J.mask
  read := J.read
  embed := J.embed
  read_wire := J.read_wire
  embed_wire := J.embed_wire
  section_id := J.section_id
  active := J.active
  zero y := congrFun (J.zero y) i

def Encoder.offset (U : Payload j) (x : BitString n) : BitString j :=
  fun i => J.mask x && U (J.read x) i

def Encoder.write (U : Payload j) (x : BitString n) : BitString j :=
  fun i => J.base x i ^^ J.offset U x i

theorem Encoder.bit (U : Payload j) (i : Fin j) :
    (fun x => J.write U x i) = (J.wire i).write (fun y => U y i) := rfl

theorem Encoder.recover (U : Payload j) : J.write U ∘ J.embed = U := by
  funext x i
  exact congrFun ((J.wire i).recover (fun y => U y i)) x

theorem Encoder.injective : Function.Injective J.write := by
  intro U V he
  rw [← J.recover U, he, J.recover V]

def Encoder.Same (a b : BitString n) :=
  ∀ x, J.mask (shift a x) = J.mask (shift b x) ∧ J.read (shift a x) = J.read (shift b x)

theorem Encoder.offset_same {a b : BitString n} (h : J.Same a b) (U : Payload j)
    (x : BitString n) : J.offset U (shift a x) = J.offset U (shift b x) := by
  funext i
  simp only [offset,(h x).1,(h x).2]

/-- We may insert an arbitrary hidden payload and a common output offset on
the prescribed sites by permuting shifts. The offset may depend on all
translated read and switch values. -/
def Encoder.Adjusts (k : ℕ) :=
  ∀ d ≤ k, ∀ (xs : Fin d → BitString n) (U : Payload j) (D : BitString n → BitString j),
    (∀ a b, J.Same a b → D a = D b) →
    ∃ e : Equiv.Perm (BitString n), (∀ a, J.Same (e a) a) ∧
      ∀ a i t, J.base (shift (e a) (xs i)) t = (J.write U (shift a (xs i)) t ^^ D a t)

/-- One permutation works for all j output bits at all the selected sites. -/
def Synchronous (k : ℕ) (F G : BitString n → BitString j) :=
  ∀ d ≤ k, ∀ xs : Fin d → BitString n, ∃ e : Equiv.Perm (BitString n),
    ∀ a i, F (shift a (xs i)) = G (shift (e a) (xs i))

theorem Encoder.matches (h : J.Adjusts k) (U V : Payload j) :
    Synchronous k (J.write U) (J.write V) := by
  intro d hd xs
  obtain ⟨e,he,hu⟩ := h d hd xs (fun y => shift (V y) (U y)) (fun _ => origin j)
    (fun _ _ _ => rfl)
  refine ⟨e, fun a i => ?_⟩
  funext t
  rw [write,write,hu,J.offset_same (he a),write]
  simp only [offset,origin,shift,Bool.xor_false]
  exact (show ∀ x b y z : Bool, (x ^^ (b && y)) = ((x ^^ (b && (y ^^ z))) ^^ (b && z))
    by decide) _ _ _ _

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
