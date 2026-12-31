module

public import QGCT.Contrast.Angles

/-!
# Translation and reflection on the finite half-step circle
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]

def node (k : Fin n) := angle n k.val
def weight (k : Fin n) := (n:ℝ)⁻¹ / sin (node k)
def width (n : ℕ) := ∑ k : Fin n, weight k

theorem sine_node (k : Fin n) : 0 < sin (node k) := by
  have h : (k.val:ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  exact step_bound (by linarith [Nat.cast_nonneg (α:=ℝ) k.val]) (by linarith)

theorem weight_pos (k : Fin n) : 0 < weight k :=
  div_pos (inv_pos.mpr (size_pos _)) (sine_node _)

theorem width_pos (n : ℕ) [NeZero n] : 0 < width n :=
  sum_pos (fun _ _ => weight_pos _) univ_nonempty

theorem cycle_sum (f : ℝ → ℝ) (hp : ∀ x, f (x+π) = f x) (j : Fin n) :
    (∑ i, f (θ i j)) = ∑ k : Fin n, f (node k) := by
  suffices h : ∀ a : ℕ, (∑ i ∈ range n, f (angle n ((i:ℝ)-a))) =
      ∑ i ∈ range n, f (angle n i) by
    simpa only [←Fin.sum_univ_eq_sum_range,θ,node] using h j.val
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    let g : ℕ → ℝ := fun i => f (angle n ((i:ℝ)-(a+1:ℕ)))
    have hg (i : ℕ) : g (i+1) = f (angle n ((i:ℝ)-a)) := by
      simp only [g,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]
    have he : g n = g 0 := by
      unfold g
      rw [show angle n ((n:ℝ)-(a+1:ℕ)) = angle n (((0:ℕ):ℝ)-(a+1:ℕ)) + π by
        unfold angle
        push_cast
        linarith only [period n],hp]
    have hh := sum_range_sub g n
    rw [sum_sub_distrib,he,sub_self,sub_eq_zero] at hh
    conv_rhs => rw [←ih]
    simp only [hg] at hh
    exact hh.symm

theorem flipped (k : Fin n) : node (Fin.rev k) = π - node k := by
  have hh : ((Fin.rev k).val:ℝ) + 1 + k.val = n := by
    exact_mod_cast (show (Fin.rev k).val + 1 + k.val = n by simp [Fin.rev];omega)
  unfold node angle
  linarith only [period n,congrArg (fun z => z * gap n) hh]

theorem cot_node (n : ℕ) [NeZero n] : (∑ k : Fin n, cot (node k)) = 0 := by
  have hh := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun k => cot (node k))
  have he (k : Fin n) : cot (node (Fin.rev k)) = - cot (node k) := by
    rw [flipped,cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub,neg_div]
  change (∑ k : Fin n, cot (node (Fin.rev k))) = _ at hh
  simp only [he,sum_neg_distrib] at hh
  linarith

theorem cot_col (j : Fin n) : (∑ i, cot (θ i j)) = 0 := by
  rw [cycle_sum cot (by intro x; simp [cot_eq_cos_div_sin,sin_add_pi,cos_add_pi]) j,cot_node]

theorem col_abs (j : Fin n) : (∑ i, |rot i j|) = width n := by
  have hp (x : ℝ) : |(n:ℝ)⁻¹ / sin (x+π)| = |(n:ℝ)⁻¹ / sin x| := by
    rw [sin_add_pi,div_neg,abs_neg]
  have hh := cycle_sum (fun x => |(n:ℝ)⁻¹ / sin x|) hp j
  refine hh.trans (sum_congr rfl fun k _ => ?_)
  exact abs_of_pos (weight_pos k)
end QGCT.Contrast
