module

public import QGCT.Marked.Galois
public import QGCT.Frobenius.Full
public import QGCT.Spectral.State

/-!
# Linear-dimensional Galois realization of the full table

Both parameter classes are fixed before any comparison is made.
Each commutator correlation is a simultaneous conjugation invariant.
Only the relative position of the two classes changes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

namespace QGCT.Frobenius


open FiniteField

def horizon (d : ℕ) := max 1 (2*d)

theorem horizon_pos (d : ℕ) : 0 < horizon d := le_max_left 1 (2*d)

instance (d : ℕ) : NeZero (horizon d) := ⟨(horizon_pos d).ne'⟩

variable (s : Bool) (i d : ℕ)

def vector := Marked.state mass (sample s i) (horizon d)

theorem matches_vector :
    Marked.Matches (Marked.clock (2*horizon d)) (vector s i d)
      (moment mass (sample s i)) (horizon d) :=
  Marked.realizes (data s i) (fun _ => freq_lt _) normalized (horizon_pos _)

theorem physical_size (hd : 0 < d) : Fintype.card (Marked.Modes (2*horizon d)) = 4*d := by
  rw [Marked.size (by have := horizon_pos d; omega),horizon]
  omega

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def left (d : ℕ) := Marked.time k p (horizon d)

def right := Marked.mark k p (horizon d) (matches_vector s i d).normalized

theorem same_classes (t : Bool) (j : ℕ) :
    IsConj (right s i d k p (frob k p (2*horizon d)))
      (right t j d k p (frob k p (2*horizon d))) :=
  Marked.same_orbit _ _ _ _ _

def pairValue (n : ℕ) := Marked.reading k p (horizon d) (left k p d) (right s i d k p) n

theorem pair_eq {n : ℕ} (hn : n ≤ horizon d) :
    pairValue s i d k p n = (correlation s i n : ℂ) := by
  rw [pairValue,left,right,Marked.reading_value,(matches_vector s i d).observe n hn,
    correlation,measured,Complex.ofReal_re]

theorem local_pair (P : Place k) (hp : degree P ≤ horizon d) :
    Marked.joint (right s i d k p (frob k p (2*horizon d))).val
      (left k p d (localFrob k p (2*horizon d) P)).val = (correlation s i (degree P) : ℂ) :=
  pair_eq _ _ _ _ _ hp

def paired : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.of fun a b => pairValue s i d k p (a.val+b.val)

theorem paired_eq :
    paired s i d k p = (observed s i d).map Complex.ofReal := by
  ext a b
  exact pair_eq _ _ _ _ _ ((show a.val+b.val ≤ 2*d by omega).trans (le_max_right _ _))

theorem paired_det :
    (paired s i d k p).det = ((observed s i d).det : ℂ) := by
  rw [paired_eq]
  exact (RingHom.map_det Complex.ofRealHom (observed s i d)).symm

end QGCT.Frobenius
