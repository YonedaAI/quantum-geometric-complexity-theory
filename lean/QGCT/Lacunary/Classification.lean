module

public import QGCT.Lacunary.Fidelity

/-!
# Classifying present and absent channels in one fixed normalized state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion
namespace QGCT.Lacunary

open QGCT.Uniform.Level

variable (s : Bool) (i d : ℕ)

theorem range_obs (p : Law) : observe p.vector s i d ∈ Set.Icc (0:ℝ) (1/2) := by
  simp only [observe,Law.measured,Complex.ofReal_re]
  exact Torsion.budget (p.data s i) (fun j => ⟨stream s i j,rfl⟩) p.total d

theorem inside (p : Law) : |observe p.vector s i d| < 1 := by
  rw [abs_of_nonneg (range_obs s i d p).1]
  exact (range_obs s i d p).2.trans_lt (by norm_num)

theorem outside {x : ℝ} (ht : Transcendental ℚ x) : ¬ IsIntegral ℤ (6 * (x:ℂ)) := by
  intro ha
  apply ht
  apply (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  have hn : IsAlgebraic ℚ (6:ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 6)
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (by norm_num : (6:ℂ) ≠ 0)) hn
    (ha.isAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int)

variable {i} {A : Set Word}

theorem silence (hi : Decides i A) (p : Law) (hd : d ∉ band s i) :
    observe p.vector s i d = 0 := by
  refine (output _ _ _ _).unique (hasSum_zero.congr_fun fun j => ?_)
  have hl : stream s i j < d := lt_of_not_ge fun hh =>
    hd (hi.initial (show stream s i j ∈ band s i from Set.mem_range_self _) hh)
  rw [step,vanishes hl,zero_div,mul_zero]

variable (M : ℕ)

theorem transcendental (hi : Decides i A) :
    Transcendental ℚ (observe (tilted M).vector s i (d+1)) ↔ d+1 ∈ band s i := by
  refine ⟨fun h => by_contra fun hn => h.ne_zero (silence s (d+1) hi _ hn),fun h => ?_⟩
  exact (active M s hi).transcendental ⟨d,h⟩

theorem group_transfer (hi : Decides i A) :
    let h := inside s i (d+1) (tilted M)
    (copy U (R h) ↔ d+1 ∈ band s i) ∧
    (Nat.card (group U (R h)) = 72 ↔ d+1 ∉ band s i) := by
  intro h
  have hz : observe (tilted M).vector s i (d+1) = 0 ↔ d+1 ∉ band s i :=
    ⟨fun he hd => ((transcendental s d M hi).mpr hd).ne_zero he,
      fun hn => silence s (d+1) hi _ hn⟩
  refine ⟨⟨?_,fun hd => free h (outside ((transcendental s d M hi).mpr hd))⟩,
    (size_iff h).trans hz⟩
  intro he
  have hh := copy_infinite he
  rw [← not_not (a := d+1 ∈ band s i),← hz,← finite_iff h]
  exact not_finite_iff_infinite.mpr hh

end QGCT.Lacunary
