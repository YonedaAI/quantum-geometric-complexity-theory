module

public import QGCT.Contrast.Unique

/-!
# Strict spectral descent on the unsigned half-step circle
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

def freq (r : ℕ) (x : ℝ) := 2*(r:ℝ)*x

def level (n r : ℕ) := ∑ a : Fin n, weight a * cos (freq r (node a))

theorem level_zero (n : ℕ) : level n 0 = width n := by simp [level,freq,width]

omit [NeZero n] in
theorem cos_step (k : ℕ) (x : ℝ) :
    cos (freq k x) - cos (freq (k+1) x) = sin (mode k x) * (2 * sin x) := by
  rw [show freq k x = mode k x - x by unfold freq mode;ring,
      show freq (k+1) x = mode k x + x by unfold freq mode;push_cast;ring,cos_sub,cos_add]
  ring

theorem node_odd (a : Fin n) : cos (freq n (node a)) = -1 ∧ sin (freq n (node a)) = 0 := by
  have he : freq n (node a) = π + (a.val:ℝ)*(2*π) := by
    unfold node angle freq
    linear_combination (2*(a.val:ℝ)+1) * period n
  rw [he,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi,cos_pi,sin_pi]
  exact ⟨rfl,rfl⟩

theorem level_step (r : Fin n) : level n r.val - level n (r.val+1) = 2 * weight r := by
  have he (a : Fin n) :
      weight a * cos (freq r.val (node a)) - weight a * cos (freq (r.val+1) (node a)) =
      2*(n:ℝ)⁻¹ * sin (mode a.val (node r)) := by
    rw [←mul_sub,cos_step,show mode r.val (node a) = mode a.val (node r) by
      unfold mode node angle;ring,weight]
    have hs := (sine_node a).ne'
    field_simp
  unfold level
  rw [←sum_sub_distrib]
  simp only [he,←mul_sum]
  have hh := sine_sum n (node r)
  change _ = 1 - cos (freq n (node r)) at hh
  rw [(node_odd r).1] at hh
  rw [weight,←mul_div_assoc,eq_div_iff (sine_node r).ne']
  linear_combination (n:ℝ)⁻¹ * hh

theorem level_descends {a b : ℕ} (h : a < b) (h' : b ≤ n) : level n b < level n a := by
  induction b, h using Nat.le_induction with
  | base =>
    have he := level_step (⟨a,by omega⟩ : Fin n)
    exact sub_pos.mp (he.symm ▸ mul_pos (by norm_num) (weight_pos _))
  | succ b hb ih =>
    have he := level_step (⟨b,by omega⟩ : Fin n)
    have hstep : level n b - level n (b+1) > 0 := by rw [he];exact mul_pos (by norm_num) (weight_pos _)
    exact (sub_pos.mp hstep).trans (ih (by omega))

theorem level_flip {a b : ℕ} (h : a+b = n) : level n b = -level n a := by
  rw [level,level,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : freq b (node i) = freq n (node i) - freq a (node i) := by
    have hh : (a:ℝ)+b = n := by exact_mod_cast h
    unfold freq
    linear_combination 2*node i * hh
  rw [he,cos_sub,(node_odd i).1,(node_odd i).2]
  ring

theorem level_missing (r : Fin n) : level n r.val = 0 ↔ 2*r.val = n := by
  have hh := level_flip (show r.val + (n - r.val) = n by omega)
  constructor
  · intro hz
    rcases lt_trichotomy r.val (n-r.val) with h|h|h
    · linarith [level_descends h (by omega : n-r.val ≤ n)]
    · omega
    linarith [level_descends h r.isLt.le]
  intro he
  rw [show n-r.val=r.val by omega] at hh
  linarith
end QGCT.Contrast
