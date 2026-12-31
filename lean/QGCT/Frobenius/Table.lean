module

public import QGCT.Periodic.Readout
public import QGCT.Spectral.Separator

/-!
# Hankel matrices from a single finite-order Frobenius element

Time zero uses the known total mass. Positive times use only
the ordinary character at powers of the same element. Twice
the requested level suffices as the periodic-word horizon.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

namespace QGCT.Frobenius


variable (s : Bool) (i M d : ℕ)
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def line (n : ℕ) : ℝ :=
  if n = 0 then ∑ j ∈ range M, mass j else reading (levels s i M) (2*d) k p n

def board : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.of fun a b => ↑(line s i M d k p (a.val + b.val))

theorem line_eq {n : ℕ} (hn : n ≤ 2*d) :
    line s i M d k p n = moment (cut M) (sample s i) n := by
  rw [line]
  split
  next he => simp [he,cut_eq]
  next he => exact agreement _ _ _ _ _ _ (Nat.pos_of_ne_zero he) hn

theorem board_eq : board s i M d k p = table (sample s i) M (d+1) := by
  ext a b
  exact congrArg Complex.ofReal (line_eq s i M d k p (n := a.val+b.val) (by omega))

def width (s : Bool) (i M d : ℕ) := capacity (sample s i) M (d+1)

theorem board_sharp : Sharp (board s i M d k p) (width s i M d) := by
  rw [board_eq]
  exact (data s i).sharp _ _

theorem width_pos (hM : 0 < M) : 0 < width s i M d := by
  apply lt_min (Nat.succ_pos _)
  exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr hM)⟩

theorem price {E : Type*} [PseudoMetricSpace E] (hM : 0 < M) (x y : E) :
    IsLeast {c | ∃ b, Carries (board s i M d k p) b ∧ c = dist x y * bits b}
      (dist x y * bits (width s i M d)) :=
  (board_sharp s i M d k p).price (width_pos s i M d hM) x y

end QGCT.Frobenius
