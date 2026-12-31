module

public import QGCT.Marked.Character
public import QGCT.Langlands.ArithmeticFrobenius

/-!
# Two Galois parameters over one extension of constants

Only the relative position of their Frobenius images depends on the
data. The two parameters need not commute with each other.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open FiniteField QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (L : ℕ) [NeZero L]

abbrev Family := Gal(Extension k p (2*L) / k) →* GL (Modes (2*L)) ℂ

def time : Family k p L :=
  parameter k p (2*L) (tick (NeZero.pos _)) (tick_return _)

variable {v w : Modes (2*L) → ℂ}

def mark (hv : star v ⬝ᵥ v = 1) : Family k p L :=
  parameter k p (2*L) (mirror hv) (mirror_return hv L)

theorem same_orbit (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1) :
    IsConj (mark k p L hv (frob k p (2*L))) (mark k p L hw (frob k p (2*L))) := by
  rw [mark,mark,parameter_frob,parameter_frob]
  exact mirror_similar hv hw

def reading (A B : Family k p L) (t : ℕ) : ℂ :=
  joint (B (frob k p (2*L))).val (A (frob k p (2*L) ^ t)).val

theorem reading_value (hv : star v ⬝ᵥ v = 1) (t : ℕ) :
    reading k p L (time k p L) (mark k p L hv) t = value v (clock (2*L) ^ t) := by
  rw [reading,time,mark,map_pow,parameter_frob,parameter_frob,read]
  rfl

theorem local_reading (A B : Family k p L) (P : Place k) :
    joint (B (frob k p (2*L))).val (A (localFrob k p (2*L) P)).val =
      reading k p L A B (degree P) := rfl

theorem simultaneous (A B A' B' : Family k p L) (G : GL (Modes (2*L)) ℂ)
    (ha : A' (frob k p (2*L)) = G * A (frob k p (2*L)) * G⁻¹)
    (hb : B' (frob k p (2*L)) = G * B (frob k p (2*L)) * G⁻¹) (t : ℕ) :
    reading k p L A' B' t = reading k p L A B t := by
  have hc (X : GL (Modes (2*L)) ℂ) : (G * X * G⁻¹)^t = G * X^t * G⁻¹ := by
    rw [← MulAut.conj_apply,← map_pow,MulAut.conj_apply]
  rw [reading,reading,map_pow A',map_pow A,ha,hb,hc]
  exact joint_conjugate G _ _

end QGCT.Marked
