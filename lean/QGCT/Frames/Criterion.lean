module

public import QGCT.Frames.Exceptional
public import QGCT.Factorization.Compact

/-!
# A sharp criterion for real Walsh tables and a strictly positive exceptional gap
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

variable {θ : ℝ}

theorem attained (d r : ℕ) (hb : 0 ≤ B) : ∃ t, IsLeast (possible d r B) t := by
  let L := fun A : Board d => loss A (exactMatrix false) univ
  have hc : Continuous L := by
    unfold L loss
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hs : possible d r B = L '' feasible _ _ r B := by
    ext z
    change (∃ A : Board d, A.rank ≤ r ∧ Budget A B ∧ L A = z) ↔
      ∃ A, (A.rank ≤ r ∧ Budget A B) ∧ L A = z
    simp [and_assoc]
  rw [hs]
  exact minimize hb hc

theorem positive_gap (hd : Odd d) (hr : r = 1 ∨ r+1 = 2^d) (hb : 0 ≤ B)
    (ht : 0 < θ) (hu : θ ≤ 1) (hp : B * Real.sqrt (2^d) = θ*r) :
    ∃ ε : ℝ, 0 < ε ∧ IsLeast (possible d r B) (optimum d r θ + ε) := by
  obtain ⟨s,hs⟩ := attained d r hb
  refine ⟨s - optimum d r θ, sub_pos.mpr (strict hd hr ht hu hp hs.1),?_⟩
  rwa [add_sub_cancel]

theorem criterion (hr : r ≤ 2^d) (hpos : 0 < r) (hb : 0 < B)
    (hu : B * Real.sqrt (2^d) ≤ r) :
    IsLeast (possible d r B) (optimum d r (B * Real.sqrt (2^d) / r)) ↔
      Even d ∨ (r ≠ 1 ∧ r+1 ≠ 2^d) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hpos
  have ha : B * Real.sqrt (2^d) / (r:ℝ) ≤ 1 := (div_le_one hp).mpr hu
  constructor
  · intro h
    by_cases hd : Even d
    · exact Or.inl hd
    right
    by_contra! he
    have hk : r = 1 ∨ r+1 = 2^d := or_iff_not_imp_left.mpr he
    exact excluded (Nat.not_even_iff_odd.mp hd) hk (by positivity) ha
      (div_mul_cancel₀ _ hp.ne').symm h.1
  intro h
  simpa only [min_eq_left ha] using minimum hr h hpos hb.le

theorem flat_iff (hr : r ≤ 2^d) (hp : 0 < r) :
    Balanced d r ↔ Even d ∨ (r ≠ 1 ∧ r+1 ≠ 2^d) := by
  refine ⟨fun H => ?_, balanced hr⟩
  let B := (r:ℝ) / Real.sqrt (2^d)
  have hb : 0 < B := by unfold B; positivity
  have he : B * Real.sqrt (2^d) = r := div_mul_cancel₀ _ (by positivity)
  apply (criterion hr hp hb he.le).mp
  have ha : B * Real.sqrt (2^d) / (r:ℝ) ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < r)).mpr he.le
  simpa only [min_eq_left ha] using H.minimum hp hb.le
end QGCT.Frames
