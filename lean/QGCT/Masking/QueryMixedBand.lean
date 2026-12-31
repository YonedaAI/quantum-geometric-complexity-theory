module

public import QGCT.Masking.QueryMixedMoments

/-!
# An explicit envelope after localization and balancing

The two balanced tables agree at every odd order. At even orders
that differ, the raw error is at most the envelope and both raw
entries are at most half the envelope times the square root of the
input-space size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity
open scoped Classical

namespace Coherent.Mixed

open Oscillation (total Good scale_pos)

variable {p m r k d n D : ℕ} {f g : BooleanFunction n}

theorem root_mono (h : m ≤ n) : Oscillation.scale m 1 ≤ Oscillation.scale n 1 := by
  unfold Oscillation.scale
  apply pow_le_pow_right₀ _ (by omega)
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (Real.sqrt_nonneg _)

theorem root_ge (n : ℕ) : 1 ≤ Oscillation.scale n 1 := by
  simpa only [Oscillation.scale,mul_zero,pow_zero] using root_mono (Nat.zero_le n)

def overhead (n D : ℕ) := 4*D+2*Oscillation.mass n D

theorem splice_band [NeZero m] (k : ℕ) {u : BooleanFunction (m+r)} (hu : Good D u)
    (v w : BooleanFunction m) (hn : k*m+m+r ≤ n) :
    Band (splice k u v) (splice k u w) D (2^(k*m+m) * (overhead n D : ℝ)) := by
  intro d hd xs
  let Y := project (k*m) m r ∘ xs
  obtain ⟨S,hS,h⟩ := Recovery.cancel_pairs Y
  rcases S.eq_empty_or_nonempty with rfl|hs
  · have he (v : BooleanFunction m) := projected k u v xs (fun F hF =>
      (h F hF).trans (prod_empty ..))
    exact Or.inl ((he v).trans (he w).symm)
  right
  let N := k*m+m+r
  let L := (2:ℝ)^(k*m+m)
  let T := Oscillation.scale N 1
  let E := L * (Oscillation.mass n D:ℝ)
  have hl : 0 < L := by unfold L; positivity
  have ht : 1 ≤ T := root_ge N
  let z := moment (u ∘ project (k*m) m r) xs
  have hz : |z| ≤ E*T := by
    have hh : moment u Y = Oscillation.total S u :=
      sum_congr rfl fun a _ => h (fun y => sign (u (shift a y))) (fun _ => sign_sq _)
    change |moment (u ∘ project (k*m) m r) xs| ≤ _
    rw [background,show moment u (project (k*m) m r ∘ xs) = Oscillation.total S u from hh,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(k*m))]
    apply (mul_le_mul_of_nonneg_left (hu.small hs (hS.trans hd)) (by positivity)).trans
    unfold E L
    rw [mul_assoc (2^(k*m+m):ℝ),mul_comm _ T]
    have hT : Oscillation.scale (m+r) 1 ≤ T := root_mono (by unfold N; omega)
    have hp : 0 < Oscillation.scale (m+r) 1 := scale_pos ..
    unfold Oscillation.mass
    gcongr
    all_goals first | omega | norm_num
  let A := L * (overhead n D:ℝ)
  have ha : A = 4*D*L + 2*E := by unfold A E overhead; push_cast; ring
  have hp : 0 ≤ E := by unfold E; positivity
  have he (x : BooleanFunction m) : |moment (splice k u x) xs - z| ≤ 2*D*L :=
    slice_error k u x xs hd
  have hx (x : BooleanFunction m) : 2*|moment (splice k u x) xs| ≤ A*T := by
    rw [ha]
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans (he x),hz,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (D:ℝ)*L)]
  refine ⟨?_,hx v,hx w⟩
  change _ ≤ A
  rw [ha]
  apply (abs_sub_le _ z _).trans
  rw [abs_sub_comm z]
  linarith only [he v,he w,hp]

theorem balance_factor (xs : Fin d → BitString (n+1)) :
    ∃ a : ℝ, |a| ≤ 2 ∧ ∀ u, moment (Noise.balance u) xs = a * moment u (Noise.rest ∘ xs) := by
  refine ⟨(∑ b : Bool, sign b ^ d) * (∏ i, sign (xs i 0)),?_,fun u => ?_⟩
  · rw [abs_mul,abs_prod]
    simp only [sign_abs,prod_const_one,mul_one]
    apply (abs_sum_le_sum_abs ..).trans
    simp [abs_pow,sign_abs]
  rw [← zmoment_cast,Noise.balance_moment]
  push_cast
  simp only [zs_cast,zmoment_cast]

theorem Band.balance {A : ℝ} (h : Band f g D A) (ha : 0 ≤ A) :
    Band (Noise.balance f) (Noise.balance g) D (2*A) := by
  intro d hd xs
  obtain ⟨a,ha',he⟩ := balance_factor xs
  rw [he,he]
  rcases h d hd (Noise.rest ∘ xs) with hh|⟨hu,hf,hg⟩
  · exact Or.inl (congrArg (a*·) hh)
  right
  rw [← mul_sub,abs_mul,abs_mul,abs_mul]
  have hh {X : ℝ} (hp : 0 ≤ X) (hx : 2*X ≤ A * Oscillation.scale n 1) :
      2*(|a| * X) ≤ 2*A*Oscillation.scale (n+1) 1 := by
    rw [mul_left_comm, mul_assoc (2:ℝ) A]
    exact mul_le_mul ha' (hx.trans (mul_le_mul_of_nonneg_left
      (root_mono (Nat.le_succ n)) ha)) (by positivity) (by positivity)
  exact ⟨mul_le_mul ha' hu (abs_nonneg _) (by positivity),hh (abs_nonneg _) hf,
    hh (abs_nonneg _) hg⟩

end Coherent.Mixed

end QGCT.Masking
