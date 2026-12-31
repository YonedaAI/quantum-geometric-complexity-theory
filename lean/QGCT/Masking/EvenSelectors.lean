module

public import QGCT.Masking.MomentReadout

/-!
# The degree lost by odd-order measurements

Simultaneously reversing the chosen bits in every pair is a single
translation. Hence a polynomial for a translated tensor entry on this
family can be replaced by its even part, lowering the degree bound
by one for every odd order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Recovery

variable {n ℓ : ℕ} {ι : Type*}

def evenPart (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ m ∈ P.support with Even (m.sum fun _ e => e), monomial m (P.coeff m)

theorem evenPart_degree (P : MvPolynomial ι ℝ) :
    (evenPart P).totalDegree ≤ 2 * (P.totalDegree / 2) := by
  apply totalDegree_finsetSum_le
  intro m hm
  have hl := le_totalDegree (mem_filter.mp hm).1
  obtain ⟨k,hk⟩ := (mem_filter.mp hm).2
  apply (totalDegree_monomial_le _ _).trans
  simp only [Function.id_def]
  omega

theorem evenPart_eval (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    2 * eval x (evenPart P) = eval x P + eval (-x) P := by
  rw [evenPart,map_sum,sum_filter,mul_sum,eval_eq x P,eval_eq (-x) P,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  have he : ∏ i ∈ m.support, (-x) i ^ m i =
      (-1:ℝ)^(m.sum fun _ e => e) * (∏ i ∈ m.support, x i ^ m i) := by
    simp only [Pi.neg_apply,neg_eq_neg_one_mul (x _),mul_pow,prod_mul_distrib,
      prod_pow_eq_pow_sum,Finsupp.sum]
  rw [he]
  rcases Nat.even_or_odd (m.sum fun _ e => e) with h|h
  · rw [ite_eq_left h,eval_monomial,h.neg_one_pow,Finsupp.prod]
    ring
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),h.neg_one_pow]
  ring

def selectorMoments (A : Finset (BitString n)) (xs : Fin ℓ → BitString (n+1)) :
    MvPolynomial (BitString n) ℝ :=
  ∑ a, ∏ i, selectorPolynomial A (shift a (xs i))

theorem selectorMoments_degree (A : Finset (BitString n)) (xs : Fin ℓ → BitString (n+1)) :
    (selectorMoments A xs).totalDegree ≤ ℓ := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_finsetProd _ _).trans
  exact (sum_le_sum fun i _ => selectorPolynomial_degree A (shift a (xs i))).trans (by simp)

theorem selectorMoments_eval (A : Finset (BitString n)) (xs : Fin ℓ → BitString (n+1))
    (b : BooleanFunction n) :
    eval (signs b) (selectorMoments A xs) = moment (selector A b) xs := by
  simp only [selectorMoments,map_sum,map_prod,selectorPolynomial_eval,moment]

theorem selector_reverse (A : Finset (BitString n)) (b : BooleanFunction n) :
    selector A (complement b) = selector A b ∘ shift (Fin.cons true (origin n)) := by
  funext x
  have ht : Fin.tail (shift (Fin.cons true (origin n)) x) = Fin.tail x := by
    funext i
    change shift _ x i.succ = x i.succ
    simp [shift,origin]
  have hh : shift (Fin.cons true (origin n)) x 0 = !(x 0) := by simp [shift]
  rw [Function.comp_apply,selector,selector,ht,hh]
  cases hx : x 0 <;> cases hb : b (Fin.tail x) <;> simp [complement,hb]

theorem selectorEven_degree (A : Finset (BitString n)) (xs : Fin ℓ → BitString (n+1)) :
    (evenPart (selectorMoments A xs)).totalDegree ≤ 2 * (ℓ/2) :=
  (evenPart_degree _).trans (Nat.mul_le_mul_left _ (Nat.div_le_div_right
    (selectorMoments_degree _ _)))

theorem selectorEven_eval (A : Finset (BitString n)) (xs : Fin ℓ → BitString (n+1))
    (b : BooleanFunction n) :
    eval (signs b) (evenPart (selectorMoments A xs)) = moment (selector A b) xs := by
  have hn : -signs b = signs (complement b) := by
    funext i
    cases h : b i <;> simp [signs,complement,h,sign]
  have he := evenPart_eval (selectorMoments A xs) (signs b)
  rw [hn,selectorMoments_eval,selectorMoments_eval,selector_reverse,moment_translate] at he
  linarith only [he]

end Recovery

end QGCT.Masking
