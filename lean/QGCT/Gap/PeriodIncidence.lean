module

public import QGCT.Gap.PeriodRows

/-!
# A common exact scale for incidence covering and packing

Assume equal fractional objective values for a nonnegative
cover and packing. There is a common positive integer demand
and capacity at which the integer values agree exactly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Incidence

variable (E : ι → Finset κ)

def load (y : ι → ℝ) (j : κ) := ∑ i, if j ∈ E i then y i else 0

structure Optimum (x : κ → ℝ) (y : ι → ℝ) : Prop where
  pos : ∀ j, 0 ≤ x j
  cover : ∀ i, 1 ≤ ∑ j ∈ E i, x j
  nonneg : ∀ i, 0 ≤ y i
  capacity : ∀ j, load E y j ≤ 1
  equal : ∑ j, x j = ∑ i, y i

def dual (y : ι → ℝ) : ι ⊕ κ → ℝ
  | .inl i => y i
  | .inr j => 1 - load E y j

theorem mix_eq (w : ι ⊕ κ → ℝ) (j : κ) :
    mix (row E) w j = load E (w ∘ Sum.inl) j + w (.inr j) := by
  simp [mix,Fintype.sum_sum_type,load,row,Pi.single_apply,Finset.sum_apply,mul_ite]

theorem rhs_eq (w : ι ⊕ κ → ℝ) : w ⬝ᵥ rhs = ∑ i, w (.inl i) := by
  simp [dotProduct,Fintype.sum_sum_type,rhs]

variable {E} {x : κ → ℝ} {y : ι → ℝ} {w : ι ⊕ κ → ℝ}

theorem Optimum.pairing (h : Optimum E x y) :
    Pairing (row E) rhs 1 x (dual E y) := by
  apply paired
  · rintro (i|j)
    · rw [slack,apply_left,rhs,sub_nonneg]
      exact h.cover i
    rw [slack,apply_right,rhs,sub_zero]
    exact h.pos j
  · rintro (i|j)
    · exact h.nonneg i
    exact sub_nonneg.mpr (h.capacity j)
  · funext j
    rw [mix_eq]
    change load E y j + (1-load E y j) = 1
    ring
  rw [rhs_eq]
  simpa [dotProduct,dual] using h.equal

theorem of_pairing (h : Pairing (row E) rhs 1 x w) : Optimum E x (w ∘ Sum.inl) := by
  refine ⟨nonneg E _ h.feasible,?_,fun i => h.pos (.inl i),?_,?_⟩
  · intro i
    simpa only [slack,apply_left,rhs,sub_nonneg] using h.feasible (.inl i)
  · intro j
    have ht := congrFun h.total j
    rw [mix_eq,Pi.one_apply] at ht
    exact (le_add_of_nonneg_right (h.pos _)).trans_eq ht
  have he := h.equal
  rw [rhs_eq] at he
  simpa [dotProduct] using he

theorem Optimum.common [DecidableEq κ] (h : Optimum E x y) :
    ∃ m : ℕ, 0 < m ∧ m^2 ≤ ∏ i, (E i).card ∧ ∃ u : κ → ℕ, ∃ v : ι → ℕ,
      (∀ i, m ≤ ∑ j ∈ E i, u j) ∧ (∀ j, (∑ i, if j ∈ E i then v i else 0) ≤ m) ∧
      ∑ j, u j = ∑ i, v i := by
  have hp (i) : (E i).Nonempty := by
    by_contra he
    have ht := h.cover i
    norm_num [not_nonempty_iff_eq_empty.mp he] at ht
  obtain ⟨m,hm,hb,z,w,hw,hz,hv,_⟩ := h.pairing.scale (separates E)
    (integer_row E) integer_rhs (fun _ => ⟨1,by simp⟩) (Incidence.nonneg E) _ (bound E hp)
  have hg := of_pairing hw
  choose u hu using hz
  choose q hq using hv
  let v := q ∘ Sum.inl
  refine ⟨m,hm,hb,u,v,?_,?_,?_⟩
  · intro i
    have he : (m:ℝ) ≤ ∑ j ∈ E i, (u j:ℝ) := by
      simp only [hu,← mul_sum]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hg.cover i)
    exact_mod_cast he
  · intro j
    have he : ((∑ i, if j ∈ E i then v i else 0 : ℕ) : ℝ) = m*load E (w ∘ Sum.inl) j := by
      rw [Nat.cast_sum,load,mul_sum]
      exact sum_congr rfl fun i _ => by split <;> simp [v,hq]
    exact Nat.cast_le.mp
      (he.le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (hg.capacity j)))
  have ht := congrArg (fun a => (m:ℝ)*a) hg.equal
  simp only [mul_sum,Function.comp_apply,← hu,← hq] at ht
  unfold v
  simp only [Function.comp_apply]
  exact_mod_cast ht

end Incidence

end QGCT.Gap.Cover.Determinants
