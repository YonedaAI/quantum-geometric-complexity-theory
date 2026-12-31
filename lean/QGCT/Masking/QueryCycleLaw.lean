module

public import QGCT.Masking.QueryMixedSquare

/-!
# Joint laws of parity outputs at a closed place

The c shifts are independent and are reused across the whole
experiment. Reading a tuple gives a binary output word. Its Walsh
coefficients are the raw powered moments on all subtuples.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity
open scoped Classical

namespace Coherent.Cycles

variable {n c d : ℕ}

def outcomes (f : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n)
    (a : Fin c → BitString n) : BitString d :=
  fun j => row f c a (xs j)

def hits (f : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) (y : BitString d) : ℝ :=
  ∑ a, if outcomes f c xs a = y then (1:ℝ) else 0

def walshHits (f : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) (w : BitString d) : ℝ :=
  ∑ a, (chi (outcomes f c xs a) w:ℝ)

theorem walsh_subtuple (xs : Fin d → BitString n) (w : BitString d) :
    ∃ i ≤ d, ∃ ys : Fin i → BitString n, ∀ f c, walshHits f c xs w = moment f ys ^ c := by
  let S := univ.filter (fun j => w j)
  let ys := fun i => xs (S.equivFin.symm i).val
  refine ⟨#S,(card_filter_le _ _).trans (by simp),ys,fun f c => ?_⟩
  rw [← row_moment]
  apply sum_congr rfl
  intro a _
  have he (j : Fin d) :
      (zs (outcomes f c xs a j && w j):ℝ) =
        if w j then sign (row f c a (xs j)) else 1 := by
    cases h : w j <;> simp [outcomes]
  rw [chi,Int.cast_prod]
  simp only [he,← prod_filter]
  rw [show univ.filter (fun j => w j) = S from rfl,← prod_coe_sort]
  exact Fintype.prod_equiv S.equivFin _ _ fun j => by
    simp only [ys,Equiv.symm_apply_apply]

theorem walsh_inverse (f : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) (y : BitString d) :
    ∑ w, walshHits f c xs w * (chi y w : ℝ) = 2^d * hits f c xs y := by
  simp only [walshHits,sum_mul,hits,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have he := congrArg (Int.cast (R := ℝ)) (orthogonality (outcomes f c xs a) y)
  push_cast at he
  simpa only [mul_ite,mul_one,mul_zero] using he

theorem walsh_forward (f : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) (w : BitString d) :
    ∑ y, hits f c xs y * (chi y w : ℝ) = walshHits f c xs w := by
  simp only [hits,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp [walshHits]

theorem abs_chi (y w : BitString d) : |(chi y w:ℝ)| = 1 := by
  have hh : |(chi y w:ℝ)|^2 = 1 := by rw [sq_abs]; exact_mod_cast chi_sq y w
  exact (sq_eq_one_iff (a := |(chi y w:ℝ)|)).mp hh |>.resolve_right
    (by linarith [abs_nonneg (chi y w:ℝ)])

theorem hit_bound {f g : BooleanFunction n} {δ : ℝ}
    (h : ∀ m ≤ d, Close f g c m δ) (xs : Fin d → BitString n) (y : BitString d) :
    |hits f c xs y - hits g c xs y| ≤ δ := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^d),← abs_mul,mul_sub,← walsh_inverse,
    ← walsh_inverse,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have he (w : BitString d) : |walshHits f c xs w * (chi y w:ℝ) -
      walshHits g c xs w * (chi y w:ℝ)| ≤ δ := by
    obtain ⟨m,hm,ys,hy⟩ := walsh_subtuple xs w
    rw [← sub_mul,abs_mul,abs_chi,mul_one,hy,hy]
    exact h m hm ys
  apply (sum_le_sum (fun w _ => he w)).trans
  simp

theorem full_moment (f : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) :
    walshHits f c xs (fun _ => true) = moment f xs ^ c := by
  rw [← row_moment]
  simp [walshHits,chi,outcomes]

end Coherent.Cycles

end QGCT.Masking
