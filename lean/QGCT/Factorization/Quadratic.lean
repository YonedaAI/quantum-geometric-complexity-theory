module

public import QGCT.Factorization.Balance
public import QGCT.Factorization.Selection
public import QGCT.Factorization.Projection

/-!
# A squared logarithm lower bound for approximate rank
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T : Type*} [LinearOrder T] [Fintype T] {m k : ℕ} {ε δ L : ℝ}

/-- The diagonal is unconstrained except for the same entry bound as the other terms. -/
theorem quadratic (A : Matrix T T ℝ) (hL : 0 < L) (ha : ∀ i j, |A i j| ≤ L)
    (hs : ∀ i j, i < j → |A i j| ≤ ε ∧ 1-ε ≤ A j i)
    (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε) (hδ : 0 ≤ δ)
    (hk : 2 * radix m ^ k ≤ Fintype.card T) :
    (k*δ)^2 ≤ 128*L^2*A.rank := by
  obtain ⟨r,x,y,hxy,hx,hy⟩ := coordinates A
  obtain ⟨s,hc,hl⟩ := select (fun i => ‖x i‖^2) (fun i => sq_nonneg _)
  rw [hx] at hl
  have hN : 0 < (Fintype.card T:ℝ) := by
    have : 0 < Fintype.card T := lt_of_lt_of_le (by unfold radix; positivity) hk
    exact_mod_cast this
  have hu (i : s) : ‖x i‖^2 ≤ 2*(A.rank:ℝ)/Fintype.card T := by
    rw [le_div_iff₀ hN,mul_comm]
    exact hl _ i.property
  have hv (j : s) : ‖y j‖^2 ≤ (Fintype.card T:ℝ)*L^2 := by
    rw [hy]
    calc
      _ ≤ ∑ _i : T, L^2 := sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha i j) 2
      _ = _ := by simp
  have h := product (k:=k) (fun i : s => x i) (fun j : s => y j)
    (fun i j hij => by simpa only [hxy] using hs _ _ hij) hm hd hδ hu hv
    (by positivity) (by positivity) (by rw [Fintype.card_coe]; omega)
  refine h.trans_eq ?_
  field_simp
  ring
end QGCT.Factorization
