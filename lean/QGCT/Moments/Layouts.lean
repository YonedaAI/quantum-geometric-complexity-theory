module

public import QGCT.Moments.Experiment
public import QGCT.TensorPricing.Euclidean

/-!
# One finite tensor transmission comparison

The tagged parity projector supplies a diagonal label for each basis
element of its image. A block of t independent labels has r^t choices.
At sufficiently large finite t a single threshold separates all
compared tables. This statement includes arbitrary additional vertices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Filter
open Real (log)

namespace QGCT.TensorPricing.Sites

variable {P : Type*} [PseudoMetricSpace P] (A : Sites P) (K : Type*) [Field K]
  {r b t : ℕ}

/-- An exact finite layout below the half-perimeter budget for b labels. -/
def fits (r b t : ℕ) : Prop :=
  ∃ c ∈ A.networkCosts K (r^t), c < t*(A.half*log b)

theorem fits_necessary (hr : 0 < r) (hb : 0 < b) (h : A.fits K r b t) : r < b := by
  obtain ⟨c,hc,hc'⟩ := h
  have h₁ := (A.price_lower K (Nat.pow_pos (n := t) hr)).trans
    (csInf_le (A.cost_bdd K (by positivity)) hc)
  rw [Nat.cast_pow,Real.log_pow] at h₁
  by_contra! hg
  have h₂ := Real.log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hg)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t))
    A.half_pos.le
  linarith only [h₁,h₃,hc']

theorem fits_eventually (hr : 2 ≤ r) (h : r < b) :
    ∀ᶠ t : ℕ in atTop, A.fits K r b t := by
  have h₀ : 0 < r := by omega
  have h₁ := mul_lt_mul_of_pos_left
    (Real.log_lt_log (Nat.cast_pos.mpr h₀) (Nat.cast_lt.mpr h)) A.half_pos
  filter_upwards [(A.power_limit K hr).eventually_lt_const h₁, eventually_gt_atTop 0]
    with t ht ht'
  rw [div_lt_iff₀ (Nat.cast_pos.mpr ht'), mul_comm _ (t:ℝ)] at ht
  exact exists_lt_of_csInf_lt (A.feasible K (by positivity)) ht

end QGCT.TensorPricing.Sites

namespace QGCT.Moments.Probe
open TensorPricing

variable {P : Type*} [PseudoMetricSpace P] (A : Sites P) (K : Type*) [Field K]
  {n m k : ℕ} (D : Probe n m) (g : BooleanFunction n)

theorem cutoff_pos (n m k : ℕ) : 0 < cutoff n m k := Nat.succ_pos _

theorem below_fits (hm : 0 < m) :
    D.Below g k ↔ ∃ t : ℕ, A.fits K (D.level g k) (cutoff n m k) t := by
  rw [D.below_rank]
  constructor
  · intro h
    exact (A.fits_eventually K (D.level_ge_two g hm) h).exists
  rintro ⟨t,ht⟩
  exact A.fits_necessary K (lt_of_lt_of_le (by decide) (D.level_ge_two g hm))
    (cutoff_pos _ _ _) ht

/-- One block size works for all row labels and all comparison functions. -/
theorem uniform_block (n k : ℕ) (hm : 0 < m) :
    ∀ᶠ t : ℕ in atTop, ∀ z : Fin m → BitString n, ∀ y : Fin m → Bool,
      ∀ g : BooleanFunction n, let D : Probe n m := ⟨z,y⟩; D.Below g k ↔ A.fits K (D.level g k) (cutoff n m k) t := by
  apply eventually_all.mpr
  intro z
  apply eventually_all.mpr
  intro y
  apply eventually_all.mpr
  intro g
  let D : Probe n m := ⟨z,y⟩
  by_cases h : D.Below g k
  · filter_upwards [A.fits_eventually K (D.level_ge_two g hm) ((D.below_rank g).mp h)] with t ht
    exact iff_of_true h ht
  exact Eventually.of_forall fun t => iff_of_false h
    (fun ht => h ((D.below_fits A K g hm).mpr ⟨t,ht⟩))

end QGCT.Moments.Probe
