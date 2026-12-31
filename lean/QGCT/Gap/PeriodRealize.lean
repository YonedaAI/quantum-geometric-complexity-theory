module

public import QGCT.Gap.PeriodCount

/-!
# Integer cover and packing coordinates

Keep only the incidence weights as integer data for the dual.
The remaining dual coordinates are recovered from the unused
capacity. The scaled gap is the difference of two integers.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Incidence

variable {E : ι → Finset κ}
variable {x : κ → ℝ} {y : ι → ℝ} {w : ι ⊕ κ → ℝ} {N m : ℕ}

variable {u U : κ → ℕ} {v V : ι → ℕ}

structure Realization (E : ι → Finset κ) (N : ℕ) (x : κ → ℝ) (w : ι ⊕ κ → ℝ)
    (u : κ → ℕ) (v : ι → ℕ) : Prop where
  valid : Contest (row E) rhs x w
  primal : ∀ j, (u j:ℝ) = N * x j
  dual : ∀ i, (v i:ℝ) = N * w (.inl i)

def Demand (E : ι → Finset κ) (N : ℕ) (u : κ → ℕ) :=
  ∀ i, N ≤ ∑ j ∈ E i, u j

def Fits [DecidableEq κ] (E : ι → Finset κ) (N : ℕ) (v : ι → ℕ) :=
  ∀ j, (∑ i, if j ∈ E i then v i else 0) ≤ N

omit [Fintype κ] in
theorem scaled_load [DecidableEq κ] {y : ι → ℝ}
    (h : ∀ i, (v i:ℝ) = N * y i) (E : ι → Finset κ) (j : κ) :
    ((∑ i, if j ∈ E i then v i else 0 : ℕ):ℝ) = N * load E y j := by
  rw [Nat.cast_sum,load,mul_sum]
  exact sum_congr rfl fun i _ => by by_cases hj : j ∈ E i <;> simp [hj,h]

theorem realize [DecidableEq κ] (hN : 0 < N) (hu : Demand E N u) (hv : Fits E N v) :
    ∃ x w, Realization E N x w u v := by
  let x j := (u j:ℝ)/N
  let y i := (v i:ℝ)/N
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hx (j) : (u j:ℝ) = N*x j := (mul_div_cancel₀ _ hp.ne').symm
  have hy (i) : (v i:ℝ) = N*y i := (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨x,dual E y,⟨?_,?_,?_⟩,hx,hy⟩
  · rintro (i|j)
    · rw [slack,apply_left,rhs,sub_nonneg]
      change 1 ≤ ∑ j ∈ E i, (u j:ℝ)/N
      rw [← sum_div,le_div_iff₀ hp,one_mul]
      exact_mod_cast hu i
    rw [slack,apply_right,rhs,sub_zero]
    unfold x
    positivity
  · rintro (i|j)
    · change 0 ≤ y i
      unfold y
      positivity
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ hp
    rw [← scaled_load hy,mul_one]
    exact_mod_cast hv j
  funext j
  rw [mix_eq]
  change load E y j + (1-load E y j) = 1
  ring

namespace Realization

variable (h : Realization E N x w u v)
include h

theorem demand : Demand E N u := by
  intro i
  have he := h.valid.feasible (.inl i)
  rw [slack,apply_left,rhs,sub_nonneg] at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [Nat.cast_sum,h.primal,← mul_sum]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) he

theorem fits [DecidableEq κ] : Fits E N v := by
  intro j
  have he := congrFun h.valid.total j
  rw [mix_eq,Pi.one_apply] at he
  have hf := (le_add_of_nonneg_right (h.valid.pos _)).trans_eq he
  have hv (i) : (v i:ℝ) = N*(w ∘ Sum.inl) i := h.dual i
  exact Nat.cast_le.mp ((scaled_load hv E j).le.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hf))

theorem amount :
    N*gap rhs x w = ((∑ j, u j : ℕ):ℝ) - ((∑ i, v i : ℕ):ℝ) := by
  rw [gap,rhs_eq,mul_sub]
  simp only [dotProduct,Pi.one_apply,one_mul,Nat.cast_sum,h.primal,h.dual,mul_sum]

theorem equal (hp : Pairing (row E) rhs 1 x w) : ∑ j, u j = ∑ i, v i := by
  have he := h.amount
  rw [gap,hp.equal,sub_self,mul_zero] at he
  exact_mod_cast sub_eq_zero.mp he.symm

end Realization

end Incidence

end QGCT.Gap.Cover.Determinants
