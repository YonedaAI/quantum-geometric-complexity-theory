module

public import QGCT.Masking.QueryMixedSlice

/-!
# Which mixed moments can distinguish the lifted tables

When the projection of a parity query cancels completely, the
payload contribution also cancels, even on the active slice.
Otherwise the common background gives a small parity sum and the
slice changes only a bounded number of translated terms.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Mixed

open Oscillation (total mass Good scale_pos)

variable {p m r k d n D : ℕ}

theorem raw_edits (f g : BooleanFunction n) (xs : Fin d → BitString n) :
    |moment f xs - moment g xs| ≤ 2*(d:ℝ)*Noise.edits f g := by
  have he := (Noise.tv_edits f g d).entries d le_rfl xs
  rw [← mul_div_assoc,← mul_assoc] at he
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^n)).mp he

theorem sheet (u v : BooleanFunction (p+r)) {w : BooleanFunction p}
    (he : v = Noise.combine u (Noise.fixed r w)) :
    Noise.edits v u ≤ 2^p := by
  let E := univ.filter fun x => v x ≠ u x
  have hh (x) (hx : x ∈ E) : back p r x = origin r := by
    by_contra h
    exact (mem_filter.mp hx).2 (by simp [he,Noise.combine,Noise.fixed,h])
  have hi : Set.InjOn (front p r) ↑E := by
    intro x hx y hy he
    rw [← append_front_back x,he,hh x hx,← hh y hy,append_front_back]
  change #E ≤ _
  rw [← card_image_iff.mpr hi]
  exact (card_le_univ _).trans (rows p).le

theorem background (u : BooleanFunction (m+r)) (xs : Fin d → BitString (p+m+r)) :
    moment (u ∘ project p m r) xs = (2:ℝ)^p * moment u (project p m r ∘ xs) := by
  rw [moment,← Equiv.sum_comp (split p m r),Fintype.sum_prod_type]
  simp only [Function.comp_apply,project_shift,project_split,sum_const,card_univ,rows,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,moment]

def Band (f g : BooleanFunction n) (D : ℕ) (A : ℝ) :=
  ∀ d ≤ D, ∀ xs : Fin d → BitString n, moment f xs = moment g xs ∨
    (|moment f xs - moment g xs| ≤ A ∧ 2*|moment f xs| ≤ A*Oscillation.scale n 1 ∧
      2*|moment g xs| ≤ A*Oscillation.scale n 1)

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

variable [NeZero m]

theorem splice_eq (k : ℕ) (u : BooleanFunction (m+r)) (f : BooleanFunction m)
    (x : BitString (k*m+m+r)) :
    splice k u f x = (splice k u (fun _ => false) x ^^ Noise.fixed r f (project (k*m) m r x)) := by
  have he : argumentWord k m (front (k*m+m) r x) =
      front m r (project (k*m) m r x) := (front_append _ _).symm
  have hh : back m r (project (k*m) m r x) = back (k*m+m) r x := back_append _ _
  simp only [splice,Noise.combine,Noise.fixed,table,masked,Function.comp_apply,he,hh]
  cases decide (back (k*m+m) r x = origin r) <;> simp

theorem sign_add (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

theorem projected (k : ℕ) (u : BooleanFunction (m+r)) (f : BooleanFunction m)
    (xs : Fin d → BitString (k*m+m+r))
    (h : ∀ F : BitString (m+r) → ℝ, (∀ x, F x^2 = 1) →
      ∏ i, F (project (k*m) m r (xs i)) = 1) :
    moment (splice k u f) xs = moment (splice k u (fun _ => false)) xs := by
  apply sum_congr rfl
  intro a _
  have hh (i) := splice_eq k u f (shift a (xs i))
  simp only [hh,sign_add,prod_mul_distrib,project_shift]
  rw [h (fun x => sign (Noise.fixed r f (shift (project (k*m) m r a) x))) (fun _ => sign_sq _),
    mul_one]

theorem slice_error (k : ℕ) (u : BooleanFunction (m+r)) (f : BooleanFunction m)
    (xs : Fin d → BitString (k*m+m+r)) (hd : d ≤ D) :
    |moment (splice k u f) xs - moment (u ∘ project (k*m) m r) xs| ≤
      2*(D:ℝ)*2^(k*m+m) := by
  apply (raw_edits ..).trans
  have he : Noise.edits (splice k u f) (u ∘ project (k*m) m r) ≤ 2^(k*m+m) :=
    sheet _ _ (w := table m k f) rfl
  exact mul_le_mul (by gcongr) (by exact_mod_cast he) (by positivity) (by positivity)

end Coherent.Mixed

end QGCT.Masking
