module

public import QGCT.Masking.QueryTaggedScore

/-!
# Removing the randomized bit from an XOR of translates

The measured channel changes by at most a common complement as the
leading hidden bits vary. The sum of the anchor signs over those bits
vanishes as soon as any hidden channel is switched.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples)
open Cycles (row row_sign)

variable {n c : ℕ}

def full (s r : BitString c) (a : Tuples n c) : Tuples (n+2) c :=
  fun i => push (r i) (push (s i) (a i))

def split (n c : ℕ) : BitString c × BitString c × Tuples n c ≃ Tuples (n+2) c where
  toFun t := full t.1 t.2.1 t.2.2
  invFun x := (fun i => rest (x i) 0,fun i => x i 0,fun i => rest (rest (x i)))
  left_inv := by rintro ⟨s,r,a⟩;simp [full]
  right_inv := by intro x;funext i;simp [full]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at *

theorem sign_of_sq {x : ℝ} (h : x^2 = 1) : ∃ b, sign b = x := by
  rcases sq_eq_one_iff.mp h with he|he
  · exact ⟨false,he.symm⟩
  exact ⟨true,he.symm⟩

theorem read_full (u v : BooleanFunction n) (s r : BitString c) (a : Tuples n c)
    (x : BitString n) :
    sign (read (row (table u v) c (full s r a)) x) =
      (∏ i, sign ((!s i) && r i)) *
      ∏ i, sign (if s i then u (shift (a i) x) else v (shift (a i) x)) := by
  rw [read,row_sign,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [translates,full,table_sign]
  cases s i <;> simp [phase,slice,address,show sign false = 1 from rfl]

theorem read_same (u v : BooleanFunction n) (s r : BitString c) (a : Tuples n c) :
    ∃ b, read (row (table u v) c (full s r a)) =
      fun x => b ^^ read (row (table u v) c (full s (origin c) a)) x := by
  obtain ⟨b,hb⟩ := sign_of_sq (show (∏ i, sign ((!s i) && r i))^2 = 1 by
    rw [← prod_pow];simp [Mixed.sign_sq])
  refine ⟨b,?_⟩
  funext x
  apply sign_injective
  rw [read_full,sign_xor,read_full,hb]
  simp [origin,show sign false = 1 from rfl]

theorem read_zero (u v : BooleanFunction n) (a : Tuples n c) :
    read (row (table u v) c (full (origin c) (origin c) a)) = row v c a := by
  funext x
  apply sign_injective
  rw [read_full,row_sign]
  simp [origin,show sign false = 1 from rfl,translates]

def label (u : BooleanFunction n) (a : Tuples n c) := ∏ i, sign (u (a i))

theorem anchor_sum (u v : BooleanFunction n) (s : BitString c) (a : Tuples n c) :
    ∑ r, sign (row (table u v) c (full s r a) (anchor n)) =
      if s = origin c then (2:ℝ)^c * label u a else 0 := by
  let F := fun i b => sign (if s i then b ^^ v (a i) else u (a i))
  have hh (r) : sign (row (table u v) c (full s r a) (anchor n)) = ∏ i, F i (r i) := by
    rw [row_sign]
    apply prod_congr rfl
    intro i _
    have ht : shift (full s r a i) (anchor n) = full s r a i := by
      rw [shift_comm,show anchor n = origin (n+2) from ?_,shift_origin]
      funext j
      cases j using Fin.cases
      · rfl
      case succ j =>
        cases j using Fin.cases <;> simp [anchor,origin,push]
    rw [translates,ht]
    simp [full,F,table]
  simp only [hh,← Fintype.prod_sum F]
  split
  next hs =>
    subst s
    simp [F,origin,label,← two_mul,prod_mul_distrib]
  next hs =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
    have hx : s i = true := by simpa [origin] using hi
    apply prod_eq_zero (mem_univ i)
    cases h : v (a i) <;> norm_num [F,hx,h,sign]

end Coherent.Tagged

end QGCT.Masking
