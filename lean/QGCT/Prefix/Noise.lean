module

public import QGCT.Prefix.Packing
public import QGCT.Prefix.Table

/-!
# A sharp half-unit threshold for loss of uniform distinguishability
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Matrix
variable {I J W : Type*} [Fintype I] [Fintype W]
    {ε : ℝ}

/-- Uniform entrywise accuracy, including a possible bias. -/
def Accurate (ε : ℝ) (B A : Matrix I J ℝ) := ∀ i j, |A i j - B i j| ≤ ε

omit [Fintype I] in
theorem exact_accurate (h : 0 ≤ ε) (B : Matrix I J ℝ) : Accurate ε B B :=
  fun _ _ => by simpa

theorem sample_bound {B A : Matrix I J ℝ} (e : 0 ≤ ε) (he : ε < 1/2)
    (ha : Accurate ε B A) (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (s : W → J) (hd : ∀ a b, a ≠ b → ∃ i, B i (s a) ≠ B i (s b)) :
    (Fintype.card W : ℝ) ≤ (3 / (1 - 2*ε))^A.rank := by
  let V := Submodule.span ℝ (Set.range A.col)
  let x (a : W) : V := ⟨A.col (s a), Submodule.subset_span (Set.mem_range_self _)⟩
  have aux (a : W) : ‖x a‖ ≤ 1 + ε := by
    rw [← Submodule.norm_coe]
    refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1 + ε)).mpr fun i => ?_
    change ‖A i (s a)‖ ≤ 1 + ε
    rw [Real.norm_eq_abs,abs_le]
    have h := abs_le.mp (ha i (s a))
    rcases hB i (s a) with h'|h' <;> constructor <;> linarith
  have sep (a b : W) (hab : a ≠ b) :
      (1/2-ε)+(1/2-ε) ≤ ‖x a - x b‖ := by
    obtain ⟨i,hi⟩ := hd a b hab
    rw [← Submodule.norm_coe]
    refine le_trans ?_ (norm_le_pi_norm _ i)
    change (1/2-ε)+(1/2-ε) ≤ ‖A i (s a) - A i (s b)‖
    rw [Real.norm_eq_abs]
    have ha' := abs_le.mp (ha i (s a))
    have hb' := abs_le.mp (ha i (s b))
    have hp := le_abs_self (A i (s a) - A i (s b))
    have hn := neg_le_abs (A i (s a) - A i (s b))
    rcases hB i (s a) with hx|hx <;> rcases hB i (s b) with hy|hy
    · exact (hi (hx.trans hy.symm)).elim
    · linarith
    · linarith
    exact (hi (hx.trans hy.symm)).elim
  have H := packing x (by linarith : 0 < 1/2-ε) (by norm_num : (0:ℝ) < 3/2)
      (fun i => by linarith [aux i]) sep
  rw [show (3/2:ℝ)/(1/2-ε) = 3/(1-2*ε) by
    field_simp [show (1/2-ε:ℝ) ≠ 0 by linarith, show (1-2*ε:ℝ) ≠ 0 by linarith]] at H
  exact H

theorem binary (i : Fin (c+1)) (j : Fin (m+1)) :
    grid D c m ℝ i j = 0 ∨ grid D c m ℝ i j = 1 := by
  rw [entry]
  split <;> simp

theorem approximate_rank (e : 0 ≤ ε) (he : ε < 1/2)
    {A : Matrix (Fin (c+1)) (Fin (m+1)) ℝ} (ha : Accurate ε (grid D c m ℝ) A) :
    ((seen D c m).card : ℝ) ≤ (3 / (1 - 2*ε))^A.rank := by
  obtain ⟨r,s,h⟩ := triangular D c m ℝ
  rw [← Fintype.card_coe]
  refine sample_bound e he ha (binary D c m) s ?_
  intro a b hab
  rcases lt_or_gt_of_ne hab with hlt|hlt
  · exact ⟨r a,by rw [h,h,ite_eq_left le_rfl,ite_eq_right (not_le_of_gt hlt)];norm_num⟩
  exact ⟨r b,by rw [h,h,ite_eq_left le_rfl,ite_eq_right (not_le_of_gt hlt)];norm_num⟩
end QGCT.Prefix
