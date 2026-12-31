module

public import QGCT.Spans.Uniform

/-!
# A uniform extra generator halves the expected excess index
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def excess (C D : Code n) (R : Finset (BitString n)) :=
  (count C R:ℝ) / count D R - 1

theorem count_pos (C : Code n) (R : Finset (BitString n)) :
    0 < (count C R:ℝ) := by exact_mod_cast positive C R

theorem excess_pos (h : D.words ⊆ C.words) (R : Finset (BitString n)) :
    0 ≤ excess C D R := by
  rw [excess,sub_nonneg,one_le_div (count_pos D R)]
  exact_mod_cast increasing R h

theorem excess_small (hk : count C R ≤ 2^k) (D : Code n) :
    excess C D R ≤ 2^k := by
  have hl : (1:ℝ) ≤ count D R := by exact_mod_cast positive D R
  refine (sub_le_self _ zero_le_one).trans ((div_le_self (count_pos C R).le hl).trans ?_)
  exact_mod_cast hk

theorem excess_large (h : D.words ⊆ C.words) (hg : g ∈ C.words) (hn : ¬ D.Fits R g) :
    1 ≤ excess C D R := by
  have he : 2 * (count D R:ℝ) ≤ count C R := by
    exact_mod_cast (doubled hn).trans (increasing R (inside h hg))
  rw [excess,le_sub_iff_add_le,le_div_iff₀ (count_pos D R)]
  linarith

theorem decrease (C D : Code n) (R : Finset (BitString n)) (g : BooleanFunction n) :
    2 * excess C (extend D g) R ≤ (count C R:ℝ) / count D R - 2 +
      (count C R:ℝ) / count D R * (if D.Fits R g then 1 else 0) := by
  unfold excess
  split
  · have h : (count D R:ℝ) ≤ count (extend D g) R :=
      by exact_mod_cast increasing R (retain D g)
    linarith [div_le_div_of_nonneg_left (count_pos C R).le (count_pos D R) h]
  rename_i hn
  have h : 2 * (count D R:ℝ) ≤ count (extend D g) R :=
    by exact_mod_cast doubled hn
  have hu := div_le_div_of_nonneg_left (count_pos C R).le
    (mul_pos (by norm_num) (count_pos D R)) h
  rw [mul_comm (2:ℝ),← div_div] at hu
  linarith

theorem halve (C D : Code n) (R : Finset (BitString n)) :
    2 * (draw C).mean (fun u => excess C (extend D u.val) R) ≤ excess C D R := by
  rw [← Law.scale]
  refine ((draw C).mono (fun u => decrease C D R u.val)).trans ?_
  rw [Law.add,Law.const,Law.scale]
  have hh := mul_le_mul_of_nonneg_left (represented_mass C D R)
    (div_nonneg (count_pos C R).le (count_pos D R).le)
  have he : (count C R:ℝ) / count D R * (count D R / (count C R:ℝ)) = 1 := by
    have hp := count_pos C R
    have hu := count_pos D R
    field_simp
  rw [he] at hh
  unfold excess
  exact (add_le_add le_rfl hh).trans (by linarith)

end QGCT.Spans
