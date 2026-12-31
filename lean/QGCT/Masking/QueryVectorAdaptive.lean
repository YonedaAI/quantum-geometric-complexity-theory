module

public import QGCT.Masking.QueryVectorIncidence

/-!
# Adaptive transcripts with one query site shared across labels
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

open Cycles (Policy)

variable (R : Reader (BitString m) n j c) (P : Policy m d)

def path (y : BitString d) (f : BooleanFunction m) : ℝ := if P.consistent f y then 1 else 0

theorem path_depends (y : BitString d) (f g : BooleanFunction m)
    (he : ∀ i, f (P.addr y i) = g (P.addr y i)) : path P y f = path P y g := by
  have hh : P.consistent f y = P.consistent g y := by simp only [Policy.consistent,he]
  rw [path,path,hh]

theorem path_total (f : BooleanFunction m) : ∑ y, path P y f = 1 := by
  obtain ⟨y,hy,hu⟩ := P.path f
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · exact ite_eq_left hy
  intro z _ hz
  exact ite_eq_right fun h => hz (hu z h)

theorem path_pair (f g : BooleanFunction m) :
    ∑ y, |path P y f - path P y g| ≤ 2 := by
  have hh (y) : |path P y f-path P y g| ≤ path P y f+path P y g := by
    unfold path
    split_ifs <;> norm_num
  apply (sum_le_sum (fun y _ => hh y)).trans
  rw [sum_add_distrib,path_total,path_total]
  norm_num

def tv (F G : BitString n → BitString j) :=
  (∑ y, |R.observed F (path P y) - R.observed G (path P y)|)/(2*((2:ℝ)^n)^c)

def sites (R : Reader (BitString m) n j c) (P : Policy m d) :=
  (footprint P).image R.site

theorem path_zero (h : Synchronous k F G)
    (hd : ∀ y, #(univ.image (R.site ∘ P.addr y))≤k) : tv R P F G = 0 := by
  have hh (y) : R.observed F (path P y) = R.observed G (path P y) := by
    apply h.test R (univ.image (P.addr y)) (by rw [image_image];exact hd y)
    exact fun _ _ he => path_depends _ _ _ _ fun i => he _ (mem_image_of_mem _ (mem_univ i))
  simp only [tv,hh,sub_self,abs_zero,sum_const_zero,zero_div]

theorem path_collision (F G : BitString n → BitString j) (a : Fin c → BitString n) :
    ∑ y, |path P y (R.row F a) - path P y (R.row G a)| ≤ 2*collisions F G (sites R P) a := by
  rcases R.coupling F G (sites R P) a with hh|hh
  · have he (y) := path_depends P y (R.row F a) (R.row G a) fun i =>
      hh _ (mem_image_of_mem _ (footprint_mem P y i))
    simp only [he,sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (collision_nonneg ..)
  exact (path_pair P _ _).trans (by simpa using hh)

theorem tv_bound (F G : BitString n → BitString j) :
    tv R P F G ≤ c*(#(sites R P):ℝ)*edits F G/2^n := by
  rw [tv,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold Reader.observed
  simp only [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    (by positivity : 0≤(2:ℝ)^n)).trans
  rw [sum_comm]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => path_collision R P F G _)
    (by positivity : 0≤(2:ℝ)^n)).trans
  rw [← mul_sum,mul_assoc,collision_sum]
  exact le_of_eq (by ring)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
