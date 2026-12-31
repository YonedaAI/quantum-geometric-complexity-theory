module

public import QGCT.Gap.PeriodScale

/-!
# Incidence covering systems

One inequality per hyperedge and one nonnegativity row per
coordinate. The squared determinant of any basis is bounded
by the product of the hyperedge sizes.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Incidence

variable (E : ι → Finset κ)

def row : ι ⊕ κ → κ → ℝ
  | .inl i => fun j => if j ∈ E i then 1 else 0
  | .inr j => Pi.single j 1

def rhs : ι ⊕ κ → ℝ
  | .inl _ => 1
  | .inr _ => 0

def size : ι ⊕ κ → ℝ
  | .inl i => (E i).card
  | .inr _ => 1

omit [Fintype ι] [Fintype κ] in
theorem integer_row (i : ι ⊕ κ) (j : κ) : integral (row E i j) := by
  rcases i with i|t
  · by_cases h : j ∈ E i
    · exact ⟨1,by simp [row,h]⟩
    exact ⟨0,by simp [row,h]⟩
  by_cases h : j = t
  · exact ⟨1,by simp [row,h]⟩
  exact ⟨0,by simp [row,Pi.single_eq_of_ne h]⟩

omit [Fintype ι] [Fintype κ] in
theorem integer_rhs (i : ι ⊕ κ) : integral (rhs i) := by
  rcases i with i|j
  · exact ⟨1,by simp [rhs]⟩
  exact ⟨0,by simp [rhs]⟩

omit [Fintype ι] in
theorem apply_left (x : κ → ℝ) (i : ι) :
    row E (.inl i) ⬝ᵥ x = ∑ j ∈ E i, x j := by
  simp only [row,dotProduct,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]

omit [Fintype ι] in
theorem apply_right (x : κ → ℝ) (j : κ) :
    row E (.inr j) ⬝ᵥ x = x j := by simp [row,single_dotProduct]

omit [Fintype ι] in
theorem separates : Separates (row E) := by
  intro z hz
  by_contra! hn
  exact hz (funext fun j => (apply_right E _ _).symm.trans (hn (.inr j)))

omit [Fintype ι] in
theorem nonneg (x : κ → ℝ) (h : Feasible (row E) rhs x) (j : κ) : 0 ≤ x j := by
  simpa only [slack,apply_right,rhs,sub_zero] using h (.inr j)

omit [Fintype ι] [Fintype κ] in
theorem size_one (h : ∀ i, (E i).Nonempty) (i : ι ⊕ κ) : 1 ≤ size E i := by
  rcases i with i|j
  · rw [size]
    exact_mod_cast (show 1 ≤ (E i).card from card_pos.mpr (h i))
  exact le_rfl

omit [Fintype ι] in
theorem norm_sq (i : ι ⊕ κ) : ∑ j, (row E i j)^2 = size E i := by
  rcases i with i|t
  · simp [row,size,ite_pow]
  simp [row,size,Pi.single_apply,ite_pow]

theorem product : ∏ i, size E i = ((∏ i, (E i).card : ℕ) : ℝ) := by
  simp [Fintype.prod_sum_type,size]

theorem bound (h : ∀ i, (E i).Nonempty) (f : κ ↪ (ι ⊕ κ)) :
    (selected (row E) f).det^2 ≤ ((∏ i, (E i).card : ℕ) : ℝ) := by
  have ht := hadamard (selected (row E) f) (size E ∘ f)
    (fun i => lt_of_lt_of_le zero_lt_one (size_one E h _)) (fun i => (norm_sq E (f i)).le)
  refine ht.trans ?_
  rw [← product E]
  change (∏ i, size E (f i)) ≤ _
  rw [← Finset.prod_map univ f (size E)]
  exact prod_mono_set_of_one_le₀ (size_one E h) (subset_univ _)

end Incidence

end QGCT.Gap.Cover.Determinants
