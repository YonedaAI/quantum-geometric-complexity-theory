module

public import QGCT.Masking.QueryTaggedReference

/-!
# Square-root control on the change of every low-order moment

When the restricted tests succeed, the discrepancy is proportional to
the square root of the edit count. The proportionality factor depends
polynomially on the order and precision.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

variable {n m d k c : ℕ} {A E : Finset (BitString n)} {v : BooleanFunction n}

def root (n : ℕ) := (Real.sqrt 2)^n

theorem root_pos (n : ℕ) : 0 < root n := by unfold root;positivity

theorem root_sq (n : ℕ) : root n ^ 2 = 2^n := by
  rw [root,Dense.swapped,Real.sq_sqrt (by norm_num)]

def sliceCost (d k : ℕ) := 16*d*width d*k + 1

def delta (d k : ℕ) := 4 * sliceCost d k

def bound (n d k : ℕ) := 4*Oscillation.mass n (width d) + delta d k

def constant (n d k c : ℕ) := (2*bound n d k)^(c-1) * delta d k

theorem sliced (ha : #A = 2*d+1) (h : SparseOffsets A) (hv : Satisfies v d k E)
    {S : Finset (BitString (n+1))} (hs : S.Nonempty) (hd : #S ≤ d) (s : Bool) :
    |sumSlice (flipSet (broadcast A v) E) v s S - sumSlice (broadcast A v) v s S| ≤
      sliceCost d k * Real.sqrt #E := by
  apply (Real.abs_le_sqrt (restricted_diff ha h hv hs hd s)).trans
  rw [Real.sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sliceCost,Real.sqrt_le_iff]
  push_cast
  exact ⟨by positivity,by nlinarith only [sq_nonneg (16*d*width d*k:ℝ),
    show 0 ≤ (16*d*width d*k:ℝ) by positivity]⟩

theorem moment_delta (ha : #A = 2*d+1) (h : SparseOffsets A) (hv : Satisfies v d k E)
    (hm : m ≤ d) (xs : Fin m → BitString (n+2)) :
    |moment (table (flipSet (broadcast A v) E) v) xs - moment (table (broadcast A v) v) xs| ≤
      delta d k * Real.sqrt #E := by
  obtain ⟨S,hs,he⟩ := moment_project xs
  rw [he,he]
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp only [hS,prod_empty,sub_self,abs_zero]
    positivity
  simp only [← sum_sub_distrib]
  simp only [← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun r _ => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun s _ => show |(∏ i, phase r s (xs i)) *
      (sumSlice (flipSet (broadcast A v) E) v s S - sumSlice (broadcast A v) v s S)| ≤
        sliceCost d k * Real.sqrt #E from ?_)).trans
  · simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,delta]
    push_cast
    exact le_of_eq (by ring)
  simp only [abs_mul,Finset.abs_prod,phase,sign_abs,prod_const_one,one_mul]
  exact sliced ha h hv hS (hs.trans hm) s

theorem precise (ha : #A = 2*d+1) (h : SparseOffsets A) (hv : Satisfies v d k E)
    (hg : Oscillation.Good (width d) v) (hm : m ≤ d) (xs : Fin m → BitString (n+2)) :
    moment (table (flipSet (broadcast A v) E) v) xs = moment (table (broadcast A v) v) xs ∨
      |moment (table (flipSet (broadcast A v) E) v) xs| ≤ bound n d k * root n ∧
      |moment (table (broadcast A v) v) xs| ≤ bound n d k * root n := by
  rcases moment_small ha h hg (flipSet (broadcast A v) E) hm xs with hu|hu
  · exact Or.inl hu
  rw [Oscillation.scale,one_mul] at hu
  have he : Real.sqrt #E ≤ root n := by
    apply le_of_sq_le_sq _ (root_pos n).le
    rw [Real.sq_sqrt (by positivity),root_sq]
    exact_mod_cast (card_le_univ E).trans_eq (rows n)
  have hh := (abs_sub_abs_le_abs_sub ..).trans ((moment_delta ha h hv hm xs).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (delta d k))))
  unfold bound root at *
  push_cast
  right
  constructor <;> linarith only [hu,hh,show 0 ≤ (delta d k:ℝ)*(Real.sqrt 2)^n by positivity]

end Coherent.Tagged

end QGCT.Masking
