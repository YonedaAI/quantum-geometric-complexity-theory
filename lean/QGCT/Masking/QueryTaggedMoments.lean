module

public import QGCT.Masking.QueryTaggedExpansion

/-!
# A two-bit switch for translated sign measurements

The first bit randomizes the sign of the second channel. After
projection away from that bit, every low-order moment either becomes
independent of the channels or inherits the small parity bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

variable {n d m : ℕ} {A : Finset (BitString n)} {v : BooleanFunction n}

def table (u v : BooleanFunction n) (x : BitString (n+2)) :=
  if rest x 0 then x 0 ^^ v (rest (rest x)) else u (rest (rest x))

def phase (r s : Bool) (x : BitString (n+2)) :=
  sign ((rest x 0 ^^ s) && (x 0 ^^ r))

theorem sum_push {R : Type} [AddCommMonoid R] (F : BitString (n+1) → R) :
    ∑ x, F x = ∑ b, ∑ y : BitString n, F (push b y) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← Equiv.sum_comp e F,Fintype.sum_prod_type]
  rfl

theorem table_edits (u u' v : BooleanFunction n) :
    edits (table u' v) (table u v) = 2*edits u' u := by
  unfold edits
  have h {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] :
      #{i | P i} = ∑ i, if P i then 1 else (0:ℕ) := by simp
  rw [h,h,sum_push]
  simp only [sum_push (n := n),Fintype.sum_bool,table,rest_push,push_zero]
  simp [two_mul]

theorem sign_xor (r s : Bool) : sign (r ^^ s) = sign r * sign s := by
  cases r <;> cases s <;> norm_num [sign]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem table_sign (u v : BooleanFunction n) (r s : Bool) (a : BitString n)
    (x : BitString (n+2)) :
    sign (table u v (shift (push r (push s a)) x)) =
      phase r s x * sign (slice u v s a (rest x)) := by
  simp only [table,rest_shift,rest_push,slice,phase]
  change sign (if rest x 0 ^^ s then (x 0 ^^ r) ^^ _ else _) = _
  split <;> simp [*,sign_xor,mul_assoc,show sign false = 1 from rfl]

theorem moment_project (xs : Fin m → BitString (n+2)) :
    ∃ S : Finset (BitString (n+1)), #S ≤ m ∧ ∀ u v : BooleanFunction n,
      moment (table u v) xs = ∑ r, ∑ s, (∏ i, phase r s (xs i)) *
        ∑ a, ∏ x ∈ S, sign (slice u v s a x) := by
  obtain ⟨S,hs,he⟩ := Recovery.cancel_pairs (fun i => rest (xs i))
  refine ⟨S,hs,fun u v => ?_⟩
  rw [moment,sum_push]
  apply sum_congr rfl
  intro r _
  rw [sum_push]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [table_sign,prod_mul_distrib]
  rw [he (fun x => sign (slice u v s a x)) (fun _ => Mixed.sign_sq _)]

theorem moment_small (ha : #A = 2*d+1) (h : SparseOffsets A) (hg : Oscillation.Good (width d) v)
    (u : BooleanFunction n) (hm : m ≤ d) (xs : Fin m → BitString (n+2)) :
    moment (table u v) xs = moment (table (broadcast A v) v) xs ∨
    |moment (table (broadcast A v) v) xs| ≤
      4*(Oscillation.scale n 1 * Oscillation.mass n (width d)) := by
  obtain ⟨S,hs,he⟩ := moment_project xs
  rw [he,he]
  rcases S.eq_empty_or_nonempty with hs'|hs'
  · left
    simp only [hs',prod_empty]
  right
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun r _ => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun s _ => show |(∏ i, phase r s (xs i)) *
        ∑ a, ∏ x ∈ S, sign (slice (broadcast A v) v s a x)| ≤
            Oscillation.scale n 1 * Oscillation.mass n (width d) from ?_)).trans
  · simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
    norm_num
    linarith
  simp only [abs_mul,Finset.abs_prod,phase,sign_abs,prod_const_one,one_mul]
  exact slice_bound ha h hg hs' (hs.trans hm) s

end Coherent.Tagged

end QGCT.Masking
