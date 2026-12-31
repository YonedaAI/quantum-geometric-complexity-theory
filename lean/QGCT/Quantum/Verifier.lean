module

public import QGCT.Quantum.Discrimination
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Coherent verifier states and their flag measurements

A witness label is retained in an orthogonal register. For any fixed probability
mass function on witnesses the state overlap is exactly the mass of agreement.
The uniform case gives an exact counting identity and a decision equivalence.
-/

@[expose] public section

noncomputable section

open Cslib.Quantum (measureProb measureProb_nonneg measureProb_univ measureProb_le_measureProb_univ)
open Finset

namespace QGCT.Quantum

section Basis

variable {ι : Type*} [Fintype ι]

/-- Projection onto computational basis coordinates selected by a Boolean test. -/
def select (keep : ι → Bool) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 fun i => if keep i then x i else 0
  map_add' x y := by
    apply PiLp.ext
    intro i
    cases h : keep i <;> simp [h]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    cases h : keep i <;> simp [h]

omit [Fintype ι] in
@[simp] lemma select_apply (keep : ι → Bool) (x : EuclideanSpace ℂ ι) (i : ι) :
    select keep x i = if keep i then x i else 0 := rfl

theorem select_projection (keep : ι → Bool) : (select keep).IsSymmetricProjection := by
  constructor
  · change select keep * select keep = select keep
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    change select keep (select keep x) i = select keep x i
    cases h : keep i <;> simp [h]
  · intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    cases h : keep i <;> simp [h]

theorem prob_select (keep : ι → Bool) (x : EuclideanSpace ℂ ι) :
    prob (select keep) x = ‖select keep x‖ ^ 2 := by
  have h := (select_projection keep).isSymmetric x (select keep x)
  have hid : select keep (select keep x) = select keep x :=
    DFunLike.congr_fun (select_projection keep).isIdempotentElem x
  rw [hid] at h
  unfold prob
  rw [← h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem prob_select_eq_measureProb (keep : ι → Bool) (x : EuclideanSpace ℂ ι) :
    prob (select keep) x = measureProb x (univ.filter fun i => keep i) := by
  rw [prob_select, EuclideanSpace.norm_sq_eq, measureProb, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  cases h : keep i <;> simp [h]

theorem select_isEffect (keep : ι → Bool) : IsEffect (select keep) := by
  intro x
  rw [prob_select_eq_measureProb, ← measureProb_univ]
  exact ⟨measureProb_nonneg _ _, measureProb_le_measureProb_univ _ _⟩

end Basis

variable {W : Type*} [Fintype W]

/-- Reversible classical action `(w,b) ↦ (w, b xor f(w))`. -/
def flagPermutation (f : W → Bool) : Equiv.Perm (W × Bool) where
  toFun u := (u.1, u.2 ^^ f u.1)
  invFun u := (u.1, u.2 ^^ f u.1)
  left_inv := by rintro ⟨w, b⟩; simp
  right_inv := by rintro ⟨w, b⟩; simp

/-- The corresponding unitary, as a complex linear isometric equivalence. -/
def flagUnitary (f : W → Bool) :
    EuclideanSpace ℂ (W × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flagPermutation f)

/-- For nonnegative mass `μ`, the coordinate `(w, f w)` has amplitude `√(μ w)`. -/
def weightedState (μ : W → ℝ) (f : W → Bool) : EuclideanSpace ℂ (W × Bool) :=
  WithLp.toLp 2 fun u => if u.2 = f u.1 then (Real.sqrt (μ u.1) : ℂ) else 0

omit [Fintype W] in
@[simp] lemma weightedState_apply (μ : W → ℝ) (f : W → Bool) (w : W) (b : Bool) :
    weightedState μ f (w, b) = if b = f w then (Real.sqrt (μ w) : ℂ) else 0 := rfl

theorem flagUnitary_prepares (μ : W → ℝ) (f : W → Bool) :
    flagUnitary f (weightedState μ (fun _ => false)) = weightedState μ f := by
  apply PiLp.ext
  rintro ⟨w, b⟩
  change weightedState μ (fun _ => false) (w, b ^^ f w) = weightedState μ f (w, b)
  cases h : f w <;> cases b <;> simp [h]

/-- A computational basis event on the verifier state has its classical probability. -/
theorem prob_select_weighted (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (f : W → Bool) (keep : W × Bool → Bool) :
    prob (select keep) (weightedState μ f) = ∑ w, if keep (w, f w) then μ w else 0 := by
  rw [prob_select_eq_measureProb, measureProb, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool]
  cases hf : f w <;>
    simp [hf, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt (hμ w)]

/-- The overlap counts precisely the witnesses where the two verifiers agree. -/
theorem inner_weightedState (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (f g : W → Bool) :
    inner ℂ (weightedState μ f) (weightedState μ g) =
      ((∑ w, if f w = g w then μ w else 0 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Complex.ofReal_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool]
  cases hf : f w <;> cases hg : g w <;>
    simp [hf, hg, RCLike.inner_apply, ← Complex.ofReal_pow, Real.sq_sqrt (hμ w)]

theorem weightedState_unit (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hsum : ∑ w, μ w = 1)
    (f : W → Bool) : ‖weightedState μ f‖ = 1 := by
  have h := congrArg Complex.re (inner_weightedState μ hμ f f)
  change prob 1 (weightedState μ f) = _ at h
  rw [prob_one] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [hsum] using h

/-- The coherent verifier with a uniform witness, including its verdict register. -/
def verifierState (f : W → Bool) : EuclideanSpace ℂ (W × Bool) :=
  weightedState (fun _ => (Fintype.card W : ℝ)⁻¹) f

theorem verifierState_prepared (f : W → Bool) :
    flagUnitary f (verifierState (fun _ => false)) = verifierState f :=
  flagUnitary_prepares _ _

theorem verifierState_unit [Nonempty W] (f : W → Bool) : ‖verifierState f‖ = 1 := by
  apply weightedState_unit _ (fun _ => by positivity)
  have h : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h]

/-- The accepting coordinates, indexed by witnesses. -/
def accepting (f : W → Bool) : Finset W := univ.filter fun w => f w

/-- Exact Born probability for the accepting flag. -/
theorem born_probability (f : W → Bool) :
    prob (select Prod.snd) (verifierState f) =
      ((accepting f).card : ℝ) / Fintype.card W := by
  unfold verifierState
  rw [prob_select_weighted _ (fun _ => by positivity), ← sum_filter]
  simp [accepting, div_eq_mul_inv]

theorem born_norm_sq (f : W → Bool) :
    ‖select Prod.snd (verifierState f)‖ ^ 2 =
      ((accepting f).card : ℝ) / Fintype.card W := by
  rw [← prob_select, born_probability]

/-- Exact positivity asks for existence, independently of how small the gap may be. -/
theorem born_positive_iff [Nonempty W] (f : W → Bool) :
    0 < prob (select Prod.snd) (verifierState f) ↔ ∃ w, f w = true := by
  have h : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [born_probability, lt_div_iff₀ h, zero_mul, Nat.cast_pos, Finset.card_pos]
  simp [accepting, Finset.Nonempty]

end QGCT.Quantum
