module

public import QGCT.Contextual.Trace
public import QGCT.Transfer.Prices

/-!
# The binary incidence matrix

A point a is incident to b when the Walsh sign at (a,b) is positive.
The pairing is symmetric and has exactly orthogonal rows. No choice of
a field extension or a projective coordinate system is required.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset

namespace QGCT.Contextual

variable {d : ℕ}

def flip (a b : BitString d) : BitString d := fun i => a i ^^ b i

lemma flip_cancel (a b : BitString d) : flip a (flip a b) = b := by
  funext i
  unfold flip
  cases a i <;> simp

lemma flip_comm (a b : BitString d) : flip a b = flip b a :=
  funext fun _ => Bool.xor_comm _ _

def translation (a : BitString d) : Equiv.Perm (BitString d) :=
  ⟨flip a, flip a, flip_cancel a, flip_cancel a⟩

def sign (a b : BitString d) : ℝ := ∏ i, if a i && b i then -1 else 1

def blank (d : ℕ) : BitString d := fun _ => false

lemma sign_comm (a b : BitString d) : sign a b = sign b a := by
  unfold sign
  exact prod_congr rfl fun _ _ => by rw [Bool.and_comm]

lemma sign_flip (a b c : BitString d) :
    sign a (flip b c) = sign a b * sign a c := by
  unfold sign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold flip
  cases a i <;> cases b i <;> cases c i <;> norm_num

@[simp] lemma sign_blank (a : BitString d) : sign a (blank d) = 1 := by
  simp [sign, blank]

lemma sign_sq (a b : BitString d) : sign a b * sign a b = 1 := by
  rw [← sign_flip, show flip b b = blank d by ext; simp [flip,blank], sign_blank]

lemma sign_cases (a b : BitString d) : sign a b = 1 ∨ sign a b = -1 := by
  have he := sign_sq a b
  exact (mul_eq_zero.mp (show (sign a b-1)*(sign a b+1) = 0 by linarith)).imp
    sub_eq_zero.mp (fun h => by linarith)

lemma sign_atom (a : BitString d) (i : Fin d) :
    sign a (fun j => decide (j=i)) = if a i then -1 else 1 := by
  rw [sign, prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

lemma sign_sum (a : BitString d) : 0 ≤ ∑ b, sign a b := by
  by_cases h : a = blank d
  · subst a
    simp_rw [sign_comm (blank d), sign_blank]
    exact sum_nonneg fun _ _ => zero_le_one
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ht : a i = true := by cases ha : a i <;> simp_all [blank]
  let z : BitString d := fun j => decide (j=i)
  have hz : sign a z = -1 := by unfold z; rw [sign_atom, ht]; rfl
  have he := Equiv.sum_comp (translation z) (sign a)
  change (∑ b, sign a (flip z b)) = _ at he
  simp only [sign_flip, hz, neg_one_mul, sum_neg_distrib] at he
  linarith

lemma orthogonal (a c : BitString d) :
    ∑ b, sign a b * sign c b = if a = c then (2:ℝ)^d else 0 := by
  by_cases h : a = c
  · subst c
    simp [sign_sq, BitString]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let z : BitString d := fun j => decide (j=i)
  have hz : sign a z * sign c z = -1 := by
    unfold z
    rw [sign_atom, sign_atom]
    cases ha : a i <;> cases hc : c i <;> simp_all
  have he := Equiv.sum_comp (translation z) (fun b => sign a b * sign c b)
  change (∑ b, sign a (flip z b) * sign c (flip z b)) = _ at he
  have hm (b) : sign a (flip z b) * sign c (flip z b) = -(sign a b * sign c b) := by
    rw [sign_flip, sign_flip, mul_mul_mul_comm, hz, neg_one_mul]
  simp only [hm, sum_neg_distrib] at he
  rw [ite_eq_right h]
  linarith

theorem sum_size (d : ℕ) (r : ℝ) : ∑ _ : BitString d, r = 2^d * r := by
  simp [BitString]

end QGCT.Contextual
