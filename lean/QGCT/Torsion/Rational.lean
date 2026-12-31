module

public import QGCT.Torsion.Signal
public import QGCT.Torsion.Free

/-!
# Executable rational tests at finite horizons

The calculation takes a finite list of levels and uses exact fractions.
No search for a relation between approximate matrices is needed.
-/

@[expose] public section
set_option autoImplicit false
open Finset
open QGCT.Spectral QGCT.Comparison

namespace QGCT.Torsion

def pointQ (i : ℕ) : ℚ := (i / ((i:ℚ)+1))^2

def testQ (d k : ℕ) : ℚ := ∏ i ∈ range d, (pointQ k - pointQ i)

def amplitude (z : ℕ → ℕ) (M d : ℕ) : ℚ :=
  (∑ j ∈ range M, (1/2:ℚ)^(j+1) * testQ d (z j)) / 12

def compute (l : List ℕ) (d : ℕ) : ℚ := amplitude (fun i => l[i]?.getD 0) l.length d

noncomputable section

theorem cast_point (k : ℕ) : (pointQ k : ℝ) = frequency k := by
  rw [pointQ,frequency,weight_eq]
  push_cast
  rfl

theorem cast_test (d k : ℕ) : (testQ d k : ℝ) = multiplier d (frequency k) := by
  rw [testQ,multiplier,Rat.cast_prod]
  simp only [Rat.cast_sub,cast_point]

variable (z : ℕ → ℕ) (M d : ℕ)

theorem cast_amplitude :
    (amplitude z M d : ℝ) = (∑ j ∈ range M, mass j * multiplier d (frequency (z j))) / 12 := by
  rw [amplitude,Rat.cast_div,Rat.cast_sum]
  simp only [Rat.cast_mul,cast_test,mass]
  push_cast
  rfl

theorem interval : (amplitude z M d : ℝ) ∈ Set.Icc (0:ℝ) (1/12) := by
  rw [cast_amplitude]
  have hl (i) : 0 ≤ mass i * multiplier d (frequency (z i)) :=
    mul_nonneg (mass_pos _).le (bounds _ _).1
  have hu : (∑ i ∈ range M, mass i * multiplier d (frequency (z i))) ≤ 1 := by
    refine (sum_le_sum (fun i (_ : i ∈ range M) =>
      mul_le_of_le_one_right (mass_pos i).le (bounds (z i) d).2)).trans ?_
    exact sum_le_hasSum (range M) (fun i _ => (mass_pos i).le) normalized
  exact ⟨div_nonneg (sum_nonneg (fun i _ => hl i)) (by norm_num),
    div_le_div_of_nonneg_right hu (by norm_num)⟩

theorem inside : |(amplitude z M d : ℝ)| < 1 := by
  rw [abs_of_nonneg (interval z M d).1]
  exact (interval z M d).2.trans_lt (by norm_num)

theorem nonzero :
    amplitude z M d ≠ 0 ↔ ∃ j < M, d ≤ z j := by
  rw [← Rat.cast_ne_zero (α := ℝ),cast_amplitude,ne_eq,div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero,or_false]
  constructor
  · intro he
    by_contra! h
    exact he (sum_eq_zero fun j hj => by rw [vanishes (h j (mem_range.mp hj)),mul_zero])
  rintro ⟨j,hj,hk⟩
  apply ne_of_gt
  exact sum_pos' (fun i _ => mul_nonneg (mass_pos _).le (bounds _ _).1)
    ⟨j,mem_range.mpr hj,mul_pos (mass_pos j) (positive hk)⟩

theorem outside {x : ℚ} (hx : x ≠ 0) (h : (x : ℝ) ∈ Set.Icc (0:ℝ) (1/12)) :
    ¬ IsIntegral ℤ (6 * ((x : ℝ) : ℂ)) := by
  intro hi
  have he : (6:ℂ) * ((x : ℝ) : ℂ) = ((6*x : ℚ) : ℂ) := by push_cast; rfl
  rw [he,Marked.rational] at hi
  obtain ⟨n,hn⟩ := hi
  have hr : (n : ℝ) = 6 * (x : ℝ) := by exact_mod_cast hn
  have hp : 0 < (x : ℝ) := lt_of_le_of_ne h.1 (Ne.symm (by exact_mod_cast hx))
  have h₁ : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have h₂ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [h.2])
  omega

end
end QGCT.Torsion
