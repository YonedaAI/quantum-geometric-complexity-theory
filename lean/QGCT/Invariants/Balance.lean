module

public import QGCT.GeometricComplexity.EquationDegree

/-!
# A height obstruction for invariant polynomials

The variables have a source and a target height. A monomial fixed by
diagonal scaling has equal source and target totals. If each variable
climbs by at most one, a drop by d takes at least d+1 factors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

variable {σ : Type*} {f : MvPolynomial σ ℂ} {m : σ →₀ ℕ}

theorem scale (r : σ → ℂ) (he : ∀ x : σ → ℂ, eval (fun i => r i * x i) f = eval x f)
    (hm : m ∈ f.support) : (∏ i ∈ m.support, r i ^ m i) = 1 := by
  let c (v : σ →₀ ℕ) := f.coeff v * ∏ i ∈ v.support, r i ^ v i
  have hp : (∑ v ∈ f.support, monomial v (c v)) = f := by
    apply MvPolynomial.funext
    intro x
    rw [← he x,map_sum,eval_eq (fun i => r i * x i)]
    apply sum_congr rfl
    intro v _
    simp only [eval_monomial,c,Finsupp.prod,mul_pow,prod_mul_distrib,mul_assoc]
  have hh := congrArg (fun p : MvPolynomial σ ℂ => p.coeff m) hp
  rw [coeff_sum,sum_eq_single_of_mem m hm,coeff_monomial,ite_eq_left rfl] at hh
  · exact mul_left_cancel₀ (mem_support_iff.mp hm) (hh.trans (mul_one _).symm)
  intro u _ hu
  rw [coeff_monomial,ite_eq_right (Ne.symm hu)]

def factor (a b : σ → ℕ) (i : σ) : ℂ := 2 ^ a i / 2 ^ b i

theorem balance (a b : σ → ℕ)
    (he : ∀ x : σ → ℂ, eval (fun i => factor a b i * x i) f = eval x f)
    (hm : m ∈ f.support) :
    (∑ i ∈ m.support, a i * m i) = ∑ i ∈ m.support, b i * m i := by
  have hh := scale _ he hm
  simp only [factor,div_pow,← pow_mul,prod_div_distrib,prod_pow_eq_pow_sum] at hh
  have ht := (div_eq_one_iff_eq (by positivity)).mp hh
  have hr : (2 : ℝ) ^ (∑ i ∈ m.support, a i * m i) =
      2 ^ (∑ i ∈ m.support, b i * m i) := by exact_mod_cast ht
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hr

theorem drop {a b : σ → ℕ} {d : ℕ} {k : σ}
    (h : (∑ i ∈ m.support, a i * m i) = ∑ i ∈ m.support, b i * m i)
    (hk : k ∈ m.support) (hd : a k + d ≤ b k)
    (hu : ∀ i ∈ m.support, a i ≤ b i + 1) :
    d < ∑ i ∈ m.support, m i := by
  have hb (i : σ) (hi : i ∈ m.support) :
      a i * m i + (if i = k then d + 1 else 0) ≤ b i * m i + m i := by
    by_cases he : i = k
    · subst i
      rw [ite_eq_left rfl]
      have hp : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
      have ht := Nat.mul_le_mul_right (m k) hd
      have hh := Nat.mul_le_mul_left d hp
      rw [add_mul] at ht
      omega
    rw [ite_eq_right he,add_zero,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (hu i hi)
  have hs := Finset.sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,h] at hs
  simpa [hk] using hs

theorem blind {a b : σ → ℕ} {x y : σ → ℂ} {d : ℕ}
    (he : ∀ z : σ → ℂ, eval (fun i => factor a b i * z i) f = eval z f)
    (hf : f.totalDegree ≤ d)
    (hu : ∀ i, x i ≠ 0 ∨ y i ≠ 0 → a i ≤ b i + 1)
    (hd : ∀ i, x i ≠ y i → a i + d ≤ b i) :
    eval x f = eval y f := by
  rw [eval_eq,eval_eq]
  refine sum_congr rfl fun m hm => congrArg (f.coeff m * ·) ?_
  by_cases h : ∀ i ∈ m.support, x i ≠ 0 ∨ y i ≠ 0
  · refine prod_congr rfl fun k hk => ?_
    have hx : x k = y k := by
      by_contra hn
      exact (not_lt.mpr ((le_totalDegree hm).trans hf))
        (drop (balance a b he hm) hk (hd _ hn) fun i hi => hu i (h i hi))
    rw [hx]
  push Not at h
  obtain ⟨i,hi,hx,hy⟩ := h
  have hz := Finsupp.mem_support_iff.mp hi
  rw [prod_eq_zero hi (by rw [hx,zero_pow hz]),prod_eq_zero hi (by rw [hy,zero_pow hz])]

end QGCT.Invariants
