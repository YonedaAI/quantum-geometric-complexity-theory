module

public import QGCT.Generation.Clock
public import QGCT.Frobenius.Unified

/-!
# Maximum operator access with no discrimination by length

Every program has the same forward and reversible spanning lengths.
The location of the pair inside the resulting algebra does vary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

namespace QGCT.Frobenius

open QGCT.Generation QGCT.Invariants

variable (s : Bool) (i d : ℕ)

theorem cyclic_vector :
    Cyclic (Marked.clock (2*horizon d)) (vector s i d) (2*horizon d) :=
  full_cycle (data s i) (fun _ => freq_lt _) normalized (horizon_pos d)
    (matches_vector s i d) (Marked.returns (NeZero.pos _))

theorem two_degrees :
    IsLeast (lengthSet (letters (Marked.clock (2*horizon d)) (Marked.reflection (vector s i d))))
      (4*horizon d - 2) ∧
    IsLeast (lengthSet (both (Marked.clock (2*horizon d)) (Marked.reflection (vector s i d))))
      (2*horizon d) := by
  have := horizon_pos d
  rw [show 4*horizon d = 2*(2*horizon d) by omega]
  exact lengths (by omega) (Marked.size (by omega)) (matches_vector s i d).unitary
    (cyclic_vector s i d)

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def tick (d : ℕ) := (left k p d (frob k p (2*horizon d))).val

def mark := (right s i d k p (frob k p (2*horizon d))).val

theorem tick_eq : tick k p d = Marked.clock (2*horizon d) := by
  rw [tick,left,Marked.time,parameter_frob]
  rfl

theorem mark_eq : mark s i d k p = Marked.reflection (vector s i d) := by
  rw [mark,right,Marked.mark,parameter_frob]
  rfl

theorem lengths_at_frob (hd : 0 < d) :
    IsLeast (lengthSet (letters (tick k p d) (mark s i d k p))) (8*d-2) ∧
    IsLeast (lengthSet (both (tick k p d) (mark s i d k p))) (4*d) := by
  rw [tick_eq,mark_eq]
  have h := two_degrees s i d
  rw [show 8*d = 4*horizon d by unfold horizon; omega,
    show 4*d = 2*horizon d by unfold horizon; omega]
  exact h

variable (t : Bool) (j : ℕ)

theorem simultaneous_class :
    Together (tick k p d) (mark s i d k p) (tick k p d) (mark t j d k p) ↔
      ∀ a, a ≤ horizon d → correlation s i a = correlation t j a := by
  rw [tick_eq,mark_eq,mark_eq,classes (Marked.size (NeZero.pos _)) (horizon_pos d)
    (cyclic_vector s i d) (cyclic_vector t j d) (matches_vector s i d) (matches_vector t j d)]
  simp only [correlation,measured,Complex.ofReal_re]

variable {s i d t j} {a : ℕ}

theorem distinguishing_degree (ha : a ≤ horizon d)
    (he : ∀ b, b < a → correlation s i b = correlation t j b)
    (hn : correlation s i a ≠ correlation t j a) :
    IsLeast (Invariants.degrees (tick k p d) (mark s i d k p) (tick k p d) (mark t j d k p)) (a+1) := by
  rw [tick_eq,mark_eq,mark_eq]
  have ho (s : Bool) (i b : ℕ) (hb : b ≤ horizon d) :
      listValues (Marked.clock (2*horizon d)) (vector s i d) b = (correlation s i b : ℂ) := by
    rw [listValues,(matches_vector s i d).observe b hb,correlation,measured,Complex.ofReal_re]
  apply (exact_degree (Marked.size (NeZero.pos _)) (cyclic_vector s i d)
    (cyclic_vector t j d) (d := a) ?_ ?_).1
  · intro b hb
    rw [ho _ _ _ (hb.le.trans ha),ho _ _ _ (hb.le.trans ha),he b hb]
  rw [ho _ _ _ ha,ho _ _ _ ha]
  exact Complex.ofReal_injective.ne hn

end QGCT.Frobenius
