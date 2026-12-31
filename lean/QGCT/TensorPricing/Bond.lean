module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Exact bond dimensions and their two-site prices

The endpoints may have arbitrary finite local spaces. A single shared index
of size d is a bond. All local coefficients are unrestricted. Rank zero is
allowed algebraically, but the logarithmic price statements assume a positive
rank or work with the pointed matrix obtained by adding an idle symbol.
-/

@[expose] public section
noncomputable section

namespace QGCT.TensorPricing

open Matrix Module

variable {X Y I K : Type*} [Field K]

def Carries (M : Matrix X Y K) (d : ℕ) : Prop :=
  ∃ (A : Matrix X (Fin d) K) (B : Matrix (Fin d) Y K), M = A * B

theorem rank_le_shared_index [Fintype I] [Finite Y]
    (A : Matrix X I K) (B : Matrix I Y K) : (A * B).rank ≤ Fintype.card I :=
  (rank_mul_le_left A B).trans (rank_le_card_width A)

theorem Carries.lower [Finite Y] {M : Matrix X Y K} {d : ℕ} (h : Carries M d) :
    M.rank ≤ d := by
  obtain ⟨A, B, rfl⟩ := h
  simpa using rank_le_shared_index A B

/-- A basis of the column space realizes the optimal bond, without a
choice of basis built into the definition of the cost. -/
theorem carries_rank [Fintype X] [Fintype Y] (M : Matrix X Y K) : Carries M M.rank := by
  classical
  rw [← finrank_range_mulVecLin]
  let L := M.mulVecLin
  let e := (finBasis K (LinearMap.range L)).equivFun
  let A := (LinearMap.range L).subtype.comp e.symm.toLinearMap
  let B := e.toLinearMap.comp L.rangeRestrict
  have he : A.comp B = Matrix.toLin' M := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (L.rangeRestrict x))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' B,
    by rw [← LinearMap.toMatrix'_comp, he, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]⟩

/-- Bits per bond. For statements involving costs, the bond has positive dimension. -/
def bits (d : ℕ) : ℝ := Real.log d / Real.log 2

lemma bits_nonneg (d : ℕ) : 0 ≤ bits d :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num)).le

@[simp] lemma bits_one : bits 1 = 0 := by simp [bits]

@[simp] lemma bits_two : bits 2 = 1 := by
  unfold bits
  rw [Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma bits_mono {d e : ℕ} (hd : 0 < d) (h : d ≤ e) : bits d ≤ bits e :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num)).le

lemma bits_pos {d : ℕ} (h : 1 < d) : 0 < bits d :=
  div_pos (Real.log_pos (by exact_mod_cast h)) (Real.log_pos (by norm_num))

@[simp] lemma bits_pow (d n : ℕ) : bits (d ^ n) = n * bits d := by
  rw [bits, bits, Nat.cast_pow, Real.log_pow, mul_div_assoc]

lemma bits_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e) : bits (d * e) = bits d + bits e := by
  rw [bits, bits, bits, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

lemma bits_prod (s : Finset I) (d : I → ℕ) (hd : ∀ i ∈ s, 0 < d i) :
    bits (∏ i ∈ s, d i) = ∑ i ∈ s, bits (d i) := by
  unfold bits
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [div_eq_mul_inv, Finset.sum_mul]
  exact fun i hi => by exact_mod_cast (hd i hi).ne'

def twoSitePrice {E : Type*} [PseudoMetricSpace E] (x y : E) (M : Matrix X Y K) : ℝ :=
  dist x y * bits M.rank

theorem carries_price {E : Type*} [PseudoMetricSpace E] [Finite Y] {M : Matrix X Y K} {d : ℕ}
    (hM : 0 < M.rank) (h : Carries M d) (x y : E) :
    twoSitePrice x y M ≤ dist x y * bits d :=
  mul_le_mul_of_nonneg_left (bits_mono hM h.lower) dist_nonneg

theorem optimal_twoSitePrice {E : Type*} [PseudoMetricSpace E] [Fintype X] [Fintype Y]
    (x y : E) (M : Matrix X Y K) (hM : 0 < M.rank) :
    IsLeast {p | ∃ d, Carries M d ∧ p = dist x y * bits d} (twoSitePrice x y M) := by
  refine ⟨⟨_, carries_rank M, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact carries_price hM hd x y

/-- Independent invertible local basis changes preserve the two-site price. -/
theorem rank_local [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : GL X K) (B : GL Y K) (M : Matrix X Y K) :
    (A.val * M * B.val).rank = M.rank := by
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have h : (A⁻¹).val * (A.val * M * B.val) * (B⁻¹).val = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  calc
    M.rank = ((A⁻¹).val * (A.val * M * B.val) * (B⁻¹).val).rank := congrArg Matrix.rank h.symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end QGCT.TensorPricing
