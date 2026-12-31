module

public import QGCT.Factorization.Means

/-!
# Logarithmic lower bound for noisy ordered inner products in any dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {x y : ℕ → H} {ε δ B : ℝ} {m N : ℕ}

theorem below (a n i j : ℕ) (h : i < j) :
    a + i*n+n ≤ a + j*n := by
  have he := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at he
  omega

/-- One application of the parallelogram law for each digit of the interval. -/
theorem descent (hs : Ordered x y N ε) (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε)
    (hB : ∀ i < N, ‖x i‖^2 + ‖y i‖^2 ≤ B) (k a : ℕ) (ha : a + radix m ^ k ≤ N) :
    ∃ u v : H, Mean x a (radix m ^ k) u ∧ Mean y a (radix m ^ k) v ∧
      ‖u‖^2 + ‖v‖^2 + k*δ/4 ≤ B := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at ha ⊢
    exact ⟨x a, y a, fun _ _ h => h _ le_rfl (by omega),
      fun _ _ h => h _ le_rfl (by omega), by simpa using hB a (by omega)⟩
  | succ k ih =>
    rw [pow_succ'] at ha ⊢
    let n := radix m ^ k
    have sub (i : ℕ) (hi : i < radix m) := ih (a+i*n) ((below a n _ _ hi).trans ha)
    choose! u v hu hv he using sub
    have ord : Ordered u v (radix m) ε := by
      intro i j hij hj
      exact Mean.cross hs (hu i (hij.trans hj)) (hv i (hij.trans hj))
        (hu j hj) (hv j hj) (below _ _ _ _ hij) ((below _ _ _ _ hj).trans ha)
    obtain ⟨i,hi,j,hj,hij⟩ := spread ord hm hd
    refine ⟨half (u i) (u j), half (v i) (v j), ?_, ?_, ?_⟩
    · exact ((hu i hi).extend (Nat.le_add_right _ _) (below _ _ _ _ hi)).mid
        ((hu j hj).extend (Nat.le_add_right _ _) (below _ _ _ _ hj))
    · exact ((hv i hi).extend (Nat.le_add_right _ _) (below _ _ _ _ hi)).mid
        ((hv j hj).extend (Nat.le_add_right _ _) (below _ _ _ _ hj))
    rw [Nat.cast_succ]
    linarith only [half_energy (u i) (u j), half_energy (v i) (v j), he i hi, he j hj, hij]

theorem energy (hs : Ordered x y N ε) (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε)
    (hB : ∀ i < N, ‖x i‖^2 + ‖y i‖^2 ≤ B) {k : ℕ} (hk : radix m ^ k ≤ N) :
    k*δ ≤ 4*B := by
  obtain ⟨u,v,_,_,h⟩ := descent hs hm hd hB k 0 (by simpa using hk)
  linarith only [h,sq_nonneg ‖u‖,sq_nonneg ‖v‖]

theorem parameters (he : ε < 1/2) : ∃ m : ℕ, 2*ε < m*(1/2-ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*ε/(1/2-ε))
  exact ⟨m,(div_lt_iff₀ (by linarith)).mp hm⟩
end QGCT.Factorization
