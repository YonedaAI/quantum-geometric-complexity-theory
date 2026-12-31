module

public import QGCT.Masking.QueryCycleReference
public import QGCT.Masking.NoiseBall

/-!
# A large perturbation family near an inexpensive table

Every sparse edit of the simultaneous reference stays within the
same explicit tolerance for all measured powers. Counting edits
then forces high exact gate cost and high submodular price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Oscillation

variable {n d m c r : ℕ} {f g : BooleanFunction n} {S : Finset (BitString n)}

def scale (n c : ℕ) : ℝ := (Real.sqrt 2)^(c*n)

theorem scale_pos (n c : ℕ) : 0 < scale n c := by unfold scale; positivity

theorem scale_one_sq (n : ℕ) : scale n 1 ^ 2 = 2 ^ n := by
  rw [scale,one_mul,← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

theorem Good.small (hg : Good d g) (hs : S.Nonempty) (hd : #S ≤ d) :
    |total S g| ≤ scale n 1 * mass n d := by
  have hm : mass n d ≤ mass n d ^ 2 := Nat.le_self_pow (by decide) _
  apply le_of_sq_le_sq _ (mul_nonneg (scale_pos ..).le (by positivity))
  rw [sq_abs,mul_pow,scale_one_sq]
  exact (hg S hs hd).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))

theorem Good.near (hg : Good d g) (hs : S.Nonempty) (hd : #S ≤ d)
    (he : (Noise.edits f g:ℝ) ≤ scale n 1) :
    |total S f| ≤ scale n 1 * (mass n d + 2*(d:ℝ)) := by
  have h := (abs_sub_abs_le_abs_sub (total S f) (total S g)).trans (edits S f g)
  have hu : 2*(#S:ℝ)*Noise.edits f g ≤ 2*(d:ℝ)*scale n 1 := by gcongr
  linarith only [h,hu,hg.small hs hd]

theorem power_difference {x y L : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) (c : ℕ) :
    |x^(c+1)-y^(c+1)| ≤ (c+1:ℝ)*L^c*|x-y| := by
  rw [← geom_sum₂_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans
  have h (j : ℕ) (hj : j ∈ range (c+1)) :
      |x^j * y^((c+1)-1-j)| ≤ L^c := by
    rw [Nat.add_sub_cancel,abs_mul,abs_pow,abs_pow]
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)
      (pow_nonneg ((abs_nonneg _).trans hx) _)).trans
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using sum_le_sum h

def weight (n d c : ℕ) := (c+1) * (mass n d + 2*d)^c * (2*d)

theorem Good.stable (hg : Good d g) (hd : #S ≤ d) (he : Noise.edits f g ≤ r)
    (hr : (r:ℝ) ≤ scale n 1) (c : ℕ) :
    |total S f ^ (c+1) - total S g ^ (c+1)| ≤ weight n d c * (r:ℝ) * scale n c := by
  have hp := scale_pos n 1
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp only [total,parity,prod_empty,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (scale_pos ..).le
  have hh : |total S g| ≤ scale n 1 * (mass n d + 2*(d:ℝ)) := by
    apply (hg.small hs hd).trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hf := hg.near hs hd ((Nat.cast_le.mpr he).trans hr)
  apply (power_difference hf hh c).trans
  have hb : |total S f - total S g| ≤ 2*(d:ℝ)*r := (edits S f g).trans (by gcongr)
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (c+1:ℝ)*(scale n 1*(mass n d + 2*(d:ℝ)))^c)).trans
  have heq : scale n c = scale n 1 ^ c := by rw [scale,scale,one_mul,mul_comm c,pow_mul]
  rw [heq,mul_pow,weight]
  push_cast
  exact le_of_eq (by ring)

theorem Good.close (hg : Good d g) (hm : m ≤ d) (he : Noise.edits f g ≤ r)
    (hr : (r:ℝ) ≤ scale n 1) (c : ℕ) :
    Cycles.Close f g (c+1) m (weight n d c * (r:ℝ) * scale n c) := by
  intro xs
  obtain ⟨S,hs⟩ := Recovery.through_distinct (n := n) (ℓ := d) ⟨⟨m,Nat.lt_succ_of_le hm⟩,xs⟩
  have hx (u : BooleanFunction n) : moment u xs = total S.val u :=
    (hs u).trans (total_eq S.val u).symm
  rw [hx,hx]
  exact hg.stable S.property he hr c

theorem lower (d c : ℕ) (hr : (r:ℝ) ≤ scale n 1) :
    ∃ f g : BooleanFunction n, size g ≤ cost n d ∧ r ≤ classExponent n (batchSize f) ∧
      ∀ m ≤ d, Cycles.Close f g (c+1) m (weight n d c * (r:ℝ) * scale n c) := by
  obtain ⟨g,hs,hg⟩ := reference n d
  have hh : r ≤ 2^n := by
    have he : (r:ℝ)^2 ≤ 2^n := (pow_le_pow_left₀ (by positivity) hr 2).trans_eq (scale_one_sq n)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans (by exact_mod_cast he)
  obtain ⟨f,he,hf⟩ := Noise.ball_price g hh
  exact ⟨f,g,hs,hf,fun _ hm => hg.close hm he hr c⟩

end Coherent.Oscillation

end QGCT.Masking
