module

public import QGCT.Torsion.Group
public import QGCT.Marked.Center

/-!
# One nonarchimedean place separates all nontrivial clock angles
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

variable (V : ValuationSubring ℂ) {t z : ℂ}

theorem norm_one {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : V.valuation z = 1 := by
  apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
  rw [← map_pow,h,map_one,one_pow]

theorem stretched {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) (hne : z ≠ 1)
    (h : 1 < V.valuation (n * t)) : 1 < V.valuation (t * (1-z)) := by
  by_contra! hh
  have hu := V.mem_of_valuation_le_one _ (norm_one V hn hz).le
  have ht := V.mem_of_valuation_le_one _ hh
  have hk (k : ℕ) : t * (1-z^k) ∈ V := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show t * (1-z^(k+1)) = t*(1-z) + z*(t*(1-z^k)) by rw [pow_succ]; ring]
      exact V.toSubring.add_mem ht (V.toSubring.mul_mem hu ih)
  have hg : ∑ k ∈ range n, z^k = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,hz,sub_self,zero_mul]
  have hm : ∑ k ∈ range n, t * (1-z^k) ∈ V := V.sum_mem fun k _ => hk k
  rw [← mul_sum,sum_sub_distrib,hg,sub_zero,sum_const,card_range,nsmul_eq_mul,mul_one,
    mul_comm] at hm
  exact h.not_ge ((V.valuation_le_one_iff _).mpr hm)

def Large (V : ValuationSubring ℂ) (t : ℝ) :=
  ∀ k : ℕ, 0 < k → k < 6 → 1 < V.valuation (t * (1-phase^k))

theorem separate {x : ℝ} (hi : ¬ IsIntegral ℤ (6*(x : ℂ))) :
    ∃ V : ValuationSubring ℂ, Large V x := by
  obtain ⟨V,hV⟩ := Marked.outside hi
  refine ⟨V,fun k hk hl => stretched V (n := 6) (by decide) ?_ ?_ (by simpa using hV)⟩
  · rw [← pow_mul,mul_comm,pow_mul,sixth,one_pow]
  intro he
  exact hl.not_ge (Nat.le_of_dvd hk ((primitive.pow_eq_one_iff_dvd k).mp he))

end QGCT.Torsion
