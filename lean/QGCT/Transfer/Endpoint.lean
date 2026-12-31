module

public import QGCT.Transfer.Lines
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The open endpoint in the compression theorem

Two lines at ±30 degrees from the central line give a projective lift with
sequential defect at most 1/2. Both proper exclusions are needed to reach
rank zero, although the total rank loss is one.
-/

@[expose] public section
noncomputable section

namespace QGCT.Endpoint

abbrev Plane := EuclideanSpace ℂ (Fin 2)

def vec (a b : ℝ) : Plane := WithLp.toLp 2 ![(a : ℂ), (b : ℂ)]

lemma dot (a b c d : ℝ) : inner ℂ (vec a b) (vec c d) = ((a * c + b * d : ℝ) : ℂ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, vec, RCLike.inner_apply, mul_comm]

lemma length_sq (a b : ℝ) : ‖vec a b‖ ^ 2 = a * a + b * b := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), dot]
  rfl

def axis : Plane := vec 1 0

def tilted (i : Bool) : Plane :=
  vec (Real.sqrt 3 / 2) (if i then 1 / 2 else -1 / 2)

lemma axis_unit : ‖axis‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [axis, length_sq]

lemma tilted_unit (i : Bool) : ‖tilted i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  unfold tilted
  rw [length_sq]
  cases i <;> norm_num <;> linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma loss (i : Bool) : ‖tilted i - line ℂ axis (tilted i)‖ = 1 / 2 := by
  have hp := Angles.pythagoras (line_project (𝕜 := ℂ) axis_unit) (tilted i)
  rw [tilted_unit, line_apply, norm_smul, axis_unit, mul_one] at hp
  have h : ‖inner ℂ axis (tilted i)‖ = Real.sqrt 3 / 2 := by
    unfold axis tilted
    rw [dot, Complex.norm_real, Real.norm_eq_abs, one_mul, zero_mul, add_zero,
      abs_of_nonneg (by positivity)]
  rw [h] at hp
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 1/2)).mp
  rw [line_apply]
  linarith only [hp, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma overlap (i j : Bool) (h : i ≠ j) : ‖inner ℂ (tilted i) (tilted j)‖ = 1 / 2 := by
  unfold tilted
  rw [dot, Complex.norm_real, Real.norm_eq_abs]
  have eq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (3:ℝ) / 4 := by
    linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [eq]
  cases i <;> cases j <;> first | contradiction | norm_num

def family : LineFamily Bool ℂ Plane (1 / 2) where
  top := line ℂ axis
  project := line_project axis_unit
  vec := tilted
  unit := tilted_unit
  nonneg := by norm_num
  loss i := (loss i).le
  overlap i j h := (overlap i j h).le

def exampleLift := family.toLift

theorem rank_top : exampleLift.rank Set.univ = 1 := by
  change Module.finrank ℂ (LinearMap.range (family.obs Set.univ)) = 1
  rw [family.full]
  exact line_rank axis_unit

theorem rank_coatom (i : Bool) : exampleLift.rank (except i) = 1 := by
  change Module.finrank ℂ (LinearMap.range (family.obs (except i))) = 1
  rw [family.coatom]
  exact line_rank (family.unit i)

theorem rank_bottom : exampleLift.rank ∅ = 0 := by
  have hn : ¬ ∃ i : Bool, (∅ : Set Bool) = except i := by
    rintro ⟨i, he⟩
    have ht : (!i) ∈ except i := by cases i <;> simp [except]
    rw [← he] at ht
    exact ht
  change Module.finrank ℂ (LinearMap.range (family.obs ∅)) = 0
  rw [family.other (by simp) hn]
  simp

theorem unstable : ¬ ∀ A B : Set Bool, A ⊆ B → exampleLift.rank A = exampleLift.rank B →
    ∀ D, exampleLift.rank (D ∩ A) = exampleLift.rank (D ∩ B) := by
  intro h
  have he := h (except false) Set.univ (Set.subset_univ _)
    ((rank_coatom _).trans rank_top.symm) (except true)
  have h0 : except true ∩ except false = ∅ := by
    ext b
    cases b <;> simp [except]
  rw [h0, rank_bottom, Set.inter_univ, rank_coatom] at he
  contradiction

/-- Even rank alone cannot be compressed to the rank deficit at the endpoint. -/
theorem sharp :
    ∃ L : ProjectiveLift Bool ℂ Plane (1 / 2),
      ¬ ∃ t : Finset Bool, t.card + L.rank ∅ ≤ L.rank Set.univ ∧ L.rank (↑t)ᶜ = L.rank ∅ := by
  refine ⟨exampleLift, ?_⟩
  rintro ⟨t, ht, he⟩
  rw [rank_top, rank_bottom] at ht
  rw [rank_bottom] at he
  by_cases h : t = ∅
  · rw [h, Finset.coe_empty, Set.compl_empty, rank_top] at he
    contradiction
  have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
  rw [Finset.coe_singleton, show ({i} : Set Bool)ᶜ = except i from rfl, rank_coatom] at he
  contradiction

end QGCT.Endpoint
