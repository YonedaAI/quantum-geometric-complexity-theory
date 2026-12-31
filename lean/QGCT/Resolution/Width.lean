module

public import QGCT.Resolution.Paired
public import QGCT.Control.Meter

/-!
# A single logarithmic filter width for all levels that can occur
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open QGCT.Torsion QGCT.Control

def width (n : ℕ) := 200 * (Nat.log 2 (2*n+1) + 1)

def window (n : ℕ) := 4 * width n * (n+3)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; omega

theorem scale_le {d : ℕ} (hd : 0 < d) : 5^(d+1) ≤ 25 * delay d := by
  cases d with
  | zero => omega
  | succ j =>
    suffices h : 5^j ≤ delay (j+1) by
      rw [show j+1+1 = 2+j by omega,pow_add,show 5^2=25 by rfl]
      exact Nat.mul_le_mul_left 25 h
    unfold delay
    rw [Nat.add_sub_cancel]
    by_cases hj : j = 0
    · subst j; decide
    exact (Nat.pow_le_pow_left (show 5 ≤ 2*(j+1)+2 by omega) j).trans (Nat.le_add_left _ _)

variable {s : Bool} {i d n j : ℕ}

theorem broad (h : d ≤ stream s i j) (hj : j ≤ 2*n) : 8*5^(d+1) ≤ width n := by
  unfold width
  rcases d.eq_zero_or_pos with rfl|hd
  · omega
  have he := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((late hd h).trans (show j+1 ≤ 2*n+1 by omega))
  have := scale_le hd
  omega

theorem earlier_levels (h : d ≤ stream s i j) (hj : j ≤ 2*n) (l : ℕ) (hl : l ≤ d) :
    ∃ a ≤ 2*n, stream s i a = l := by
  rcases (hl.trans h).eq_or_lt with he|he
  · exact ⟨j,hj,he.symm⟩
  obtain ⟨a,ha,hv⟩ := earlier he
  exact ⟨_,by omega,hv⟩

theorem required [FiniteDimensional ℂ E] {B : Experiment E} {x : E}
    (hm : Meets (stream s i) (2*n+1) d)
    (h : Close (device (phases s i)) B (input ()) x (tol n) (window n)) :
    2*(d+1) ≤ finrank ℂ E := by
  obtain ⟨j,hj,hd⟩ := hm
  have hj' : j ≤ 2*n := by omega
  apply count_pairs (broad hd hj')
  intro l hl
  obtain ⟨a,ha,hv⟩ := earlier_levels hd hj' l hl
  have hh := must_hit (width_pos n) ha h
  change Hits B (width n) (point (stream s i a)) at hh
  rwa [hv] at hh

end QGCT.Resolution
