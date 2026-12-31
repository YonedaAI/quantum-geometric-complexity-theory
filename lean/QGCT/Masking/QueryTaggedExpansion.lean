module

public import QGCT.Masking.QueryTaggedSupports

/-!
# Joint parity cancellation for two related channels

Take one table and the XOR of its translates over a thin offset
set. Each nonempty low-order parity of the two channels becomes a
nonempty parity of the original table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Cycles (row row_sign)
open Oscillation (Good)

variable {n d : ℕ} {A : Finset (BitString n)} {v : BooleanFunction n}

theorem cancel {I : Type} (T : Finset I) (z : I → BitString n) :
    ∃ R : Finset (BitString n), #R ≤ #T ∧
      ∀ F : BitString n → ℝ, (∀ x, F x ^ 2 = 1) →
        ∏ i ∈ T, F (z i) = ∏ x ∈ R, F x := by
  obtain ⟨R,hr,he⟩ := Recovery.cancel_pairs (fun i => z (T.equivFin.symm i).val)
  refine ⟨R,hr,fun F hf => ?_⟩
  rw [← he F hf,← prod_coe_sort]
  exact Fintype.prod_equiv T.equivFin _ _ fun i => by simp

def width (d : ℕ) := d*(2*d+1)

theorem reduce (ha : #A = 2*d+1) (h : SparseOffsets A)
    {S : Finset (BitString (n+1))} (hs : S.Nonempty) (hd : #S ≤ d) (s : Bool) :
    ∃ R : Finset (BitString n), R.Nonempty ∧ #R ≤ width d ∧
      ∀ F : BitString n → ℝ, (∀ x, F x ^ 2 = 1) →
        ∏ x ∈ S, ∏ y ∈ blocks A s x, F y = ∏ y ∈ R, F y := by
  let T := S.sigma (α := fun _ => BitString n) (blocks A s)
  obtain ⟨R,hr,he⟩ := cancel T (fun i => i.2)
  have hh (F : BitString n → ℝ) (hf : ∀ x, F x ^ 2 = (1:ℝ)) :
      ∏ x ∈ S, ∏ y ∈ blocks A s x, F y = ∏ y ∈ R, F y := by
    simpa only [T,prod_sigma] using he F hf
  refine ⟨R,?_,hr.trans ?_,hh⟩
  · obtain ⟨x,hx,z,hz,hu⟩ := private_point ha h hs hd s
    let F := fun y => if z = y then (-1:ℝ) else 1
    have hv := hh F (fun y => by unfold F; split <;> norm_num)
    by_contra! hR
    rw [hR,prod_empty,prod_eq_single_of_mem x hx] at hv
    · norm_num [F,hz] at hv
    intro y hy hxy
    simp [F,hu y hy hxy]
  unfold T
  rw [card_sigma]
  apply (sum_le_sum fun x _ => offset_size A ha s x).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hd

def broadcast (A : Finset (BitString n)) (v : BooleanFunction n) :=
  row v #A (Recovery.labels A)

def slice (u v : BooleanFunction n) (s : Bool) (a : BitString n) (x : BitString (n+1)) :=
  if x 0 ^^ s then v (shift a (rest x)) else u (shift a (rest x))

theorem slice_sign (A : Finset (BitString n)) (v : BooleanFunction n)
    (s : Bool) (a : BitString n) (x : BitString (n+1)) :
    sign (slice (broadcast A v) v s a x) = ∏ y ∈ blocks A s x, sign (v (shift a y)) := by
  unfold slice blocks
  split
  · rw [prod_singleton]
  rw [broadcast,row_sign,prod_image (show Set.InjOn (shift (rest x)) ↑A from (Rigidity.translate (rest x)).injective.injOn)]
  rw [Recovery.labels_prod A (fun r => sign (translates v r (shift a (rest x))))]
  apply prod_congr rfl
  intro y _
  have he : shift y (shift a (rest x)) = shift a (shift (rest x) y) := by
    funext
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  rw [translates,he]

theorem slice_bound (ha : #A = 2*d+1) (h : SparseOffsets A) (hg : Good (width d) v)
    {S : Finset (BitString (n+1))} (hs : S.Nonempty) (hd : #S ≤ d) (s : Bool) :
    |∑ a, ∏ x ∈ S, sign (slice (broadcast A v) v s a x)| ≤
      Oscillation.scale n 1 * Oscillation.mass n (width d) := by
  obtain ⟨R,hr,hR,he⟩ := reduce ha h hs hd s
  have hu (a) : ∏ x ∈ S, sign (slice (broadcast A v) v s a x) = Oscillation.parity v R a := by
    simp only [slice_sign]
    exact he (fun y => sign (v (shift a y))) (fun _ => Mixed.sign_sq _)
  simp only [hu]
  exact hg.small hr hR

end Coherent.Tagged

end QGCT.Masking
