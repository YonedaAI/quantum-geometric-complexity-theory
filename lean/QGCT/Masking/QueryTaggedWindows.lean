module

public import QGCT.Masking.QueryTaggedSelection

/-!
# The exact contribution from a fixed edit set

For each projected parity and channel choice only shifts having an
odd number of hits matter. The resulting difference is twice a single
parity sum restricted to a set of at most degree times edit size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

variable {n d k m : ℕ} {A E : Finset (BitString n)} {u v : BooleanFunction n}
    {S : Finset (BitString (n+1))}

def hit (E : Finset (BitString n)) (s : Bool) (a : BitString n) (x : BitString (n+1)) :=
  (!(x 0 ^^ s)) && decide (shift a (rest x) ∈ E)

def markSign (E : Finset (BitString n)) (s : Bool) (S : Finset (BitString (n+1)))
    (a : BitString n) := ∏ x ∈ S, sign (hit E s a x)

def window (E : Finset (BitString n)) (s : Bool) (S : Finset (BitString (n+1))) :=
  univ.filter fun a => markSign E s S a ≠ 1

abbrev Pattern (n d : ℕ) := Bool × (Fin d → BitString (n+1))

def windows (E : Finset (BitString n)) (d : ℕ) (x : Pattern n d) :=
  window E x.1 (univ.image x.2)

def Satisfies (v : BooleanFunction n) (d k : ℕ) (E : Finset (BitString n)) :=
  Restricted.Bounded (windows E d) (width d) k v

theorem window_size (E : Finset (BitString n)) (s : Bool) (S : Finset (BitString (n+1))) :
    #(window E s S) ≤ #S * #E := by
  let T := S.biUnion fun x => E.image (shift (rest x))
  have hh : window E s S ⊆ T := by
    intro a ha
    by_contra hn
    apply (mem_filter.mp ha).2
    apply prod_eq_one
    intro x hx
    have he : shift a (rest x) ∉ E := by
      intro he
      apply hn
      refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨_,he,?_⟩⟩
      rw [shift_comm a,shift_twice]
    simp [hit,he,sign]
  apply ((card_le_card hh).trans card_biUnion_le).trans
  exact (sum_le_sum fun x _ => card_image_le (f := shift (rest x)) (s := E)).trans_eq (by simp)

theorem hit_sign (u v : BooleanFunction n) (E : Finset (BitString n)) (s a x) :
    sign (slice (flipSet u E) v s a x) = sign (hit E s a x) * sign (slice u v s a x) := by
  cases h : (x 0 ^^ s) <;> by_cases he : shift a (rest x) ∈ E <;>
    simp [slice,hit,flipSet,h,he,sign]
  cases u (shift a (rest x)) <;> rfl

def sumSlice (u v : BooleanFunction n) (s : Bool) (S : Finset (BitString (n+1))) :=
  ∑ a, ∏ x ∈ S, sign (slice u v s a x)

theorem window_diff (u v : BooleanFunction n) (E : Finset (BitString n)) (s : Bool)
    (S : Finset (BitString (n+1))) :
    sumSlice (flipSet u E) v s S - sumSlice u v s S =
      -2 * ∑ a ∈ window E s S, ∏ x ∈ S, sign (slice u v s a x) := by
  rw [sumSlice,sumSlice,← sum_sub_distrib,window,sum_filter,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [hit_sign,prod_mul_distrib,← markSign.eq_def]
  have hh : markSign E s S a ^ 2 = 1 := by
    simp [markSign,← prod_pow,Mixed.sign_sq]
  rcases sq_eq_one_iff.mp hh with h|h
  · simp [h]
  norm_num [h]
  ring

theorem restricted_diff (ha : #A = 2*d+1) (h : SparseOffsets A) (hv : Satisfies v d k E)
    (hs : S.Nonempty) (hd : #S ≤ d) (s : Bool) :
    (sumSlice (flipSet (broadcast A v) E) v s S - sumSlice (broadcast A v) v s S)^2 ≤
      (16*d*width d*k:ℝ)*#E := by
  obtain ⟨R,hr,hR,he⟩ := reduce ha h hs hd s
  have hu (a) : ∏ x ∈ S, sign (slice (broadcast A v) v s a x) = Oscillation.parity v R a := by
    simp only [slice_sign]
    exact he (fun y => sign (v (shift a y))) (fun _ => Mixed.sign_sq _)
  rw [window_diff,mul_pow]
  simp only [hu]
  have hh : (∑ a ∈ window E s S, Oscillation.parity v R a)^2 ≤
      4*(#(window E s S):ℝ)*width d*k := by
    obtain ⟨z,hz⟩ := Oscillation.enumerate hs hd
    rw [← hz]
    exact hv (s,z) R hr hR
  have hn : (#(window E s S):ℝ) ≤ (d:ℝ)*#E :=
    by exact_mod_cast (window_size E s S).trans (Nat.mul_le_mul_right _ hd)
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (-2:ℝ)^2)).trans
  linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (width d:ℝ)*k)]

end Coherent.Tagged

end QGCT.Masking
