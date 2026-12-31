module

public import QGCT.Quantum.SatNeighborWeight

/-!
# Joint tests and public dependence of every gate
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

variable {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {W : X → X → ℝ} {D : Process X A Z} {T : ℕ}
namespace Process

/-- The observed probability gap left after allowing the final test itself
to change between instances. Both effects in the deduction act on the
same second state. -/
def residual (D : Process X A Z) (T : ℕ) (x y : X) := max 0
  (|D.accept T x - D.accept T y| - |prob (D.test x) (D.state T y) - D.accept T y|)

omit [Fintype X] in
lemma residual_le (D : Process X A Z) (T : ℕ) (x y : X) :
    D.residual T x y ≤ |prob (D.test x) (D.state T x) - prob (D.test x) (D.state T y)| :=
  max_le (abs_nonneg _) (sub_le_iff_le_add.mpr (abs_sub_le _ _ _))

/-- The weighted acceptance requirement is paid by only three resources.
The first is the input dependence of the initial quantum advice, the
second is address sensitivity weighted by the actual query mass, and
the last is input dependence of the intermediate unitaries. -/
theorem adversary (D : Process X A Z) (hw : ∀ x y, 0 ≤ W x y)
    (hs : ∀ x y, W x y = W y x) {T : ℕ} {δ : X → X → ℝ}
    (hd : ∀ x y, W x y ≠ 0 → 0 ≤ δ x y)
    (he : ∀ x y, W x y ≠ 0 → δ x y ≤ D.residual T x y) :
    total W (fun x y => separation (δ x y)) ≤ D.strain W 0 +
      ∑ t ∈ range T, (4 * D.access W t + 2 * total W (D.motion t)) := by
  refine le_trans ?_ (D.weighted hw hs T)
  exact total_mono hw fun x y h => distinguish (D.unit_state _ _) (D.unit_state _ _)
    (D.effect x) (hd _ _ h) ((he _ _ h).trans (D.residual_le T x y))

theorem fixed (D : Process X A Z) (hw : ∀ x y, 0 ≤ W x y)
    (hs : ∀ x y, W x y = W y x) {T : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hg : ∀ x y, W x y ≠ 0 → δ ≤ |D.accept T x - D.accept T y|)
    (ht : ∀ x y, W x y ≠ 0 → D.test x = D.test y)
    (hu : ∀ t < T, ∀ x y, W x y ≠ 0 → D.layer t x = D.layer t y) :
    mass W * separation δ ≤ D.strain W 0 + 4 * ∑ t ∈ range T, D.access W t := by
  have h : ∀ x y, W x y ≠ 0 → δ ≤ D.residual T x y := by
    intro x y he
    refine (hg x y he).trans ?_
    rw [residual,ht x y he,show prob (D.test y) (D.state T y) = D.accept T y from rfl,
      sub_self,abs_zero,sub_zero]
    exact le_max_right _ _
  have hh := D.adversary hw hs (δ:=fun _ _ => δ) (fun _ _ _ => hd) h
  rw [total_const] at hh
  refine hh.trans (add_le_add_right ?_ _)
  rw [mul_sum]
  refine sum_le_sum fun t hT => add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) ?_)
  rw [show (0:ℝ) = total W (fun _ _ => 0) from by rw [total_const,mul_zero]]
  exact total_mono hw fun x y hxy => by simp [motion,hu t (mem_range.mp hT) x y hxy]

lemma common (D : Process X A Z) (hs : ∀ x y, W x y ≠ 0 → D.start x = D.start y) :
    D.strain W 0 = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases h : W x y = 0
  · simp [h]
  simp [state,hs x y h]

lemma limited (D : Process X A Z) (W : X → X → ℝ) (t : ℕ)
    {c : X → ℝ} (hc : ∀ x a, addressIncidence (W x) (D.oracle t x) (D.oracle t) a ≤ c x) :
    D.access W t ≤ ∑ x, c x := by
  refine sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ u : (A × Z) × Bool, c x * ‖D.state t x u‖ ^ 2 :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hc x u.1.1) (sq_nonneg _)
    _ = c x := by rw [← mul_sum,← EuclideanSpace.norm_sq_eq,unit_state,one_pow,mul_one]

end Process

end QGCT.Quantum.SatNeighbor
