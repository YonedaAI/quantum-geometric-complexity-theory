module

public import QGCT.TensorPricing.TriangleLocalRank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A one-dimensional kernel obstruction

Suppose that the first terminal has one extra input dimension. Every
off-diagonal block then lies on the same kernel line. If one nonzero block
on that line is a product vector `u ⊗ v`, each diagonal block can be tested
by a product functional killing `u ⊗ v` and giving value one on that block.
The matrix of all the mixed tests factors through the opposite bond.
Its diagonal is one, and its off-diagonal part has square zero, since
the test at any intermediate index kills either `u` or `v`.

This recovers the saturated-terminal inequality under an explicit local
rank condition, although a full inverse no longer exists.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset Module

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I : Type*} [Field K]

section Tests

variable [Fintype P] [Fintype S]

/-- Separate a matrix from a fixed product line by a single product test. -/
theorem separating_test (D : Matrix P S K) (u : P → K) (v : S → K)
    (p₀ : P) (s₀ : S) (hu : u p₀ ≠ 0) (hv : v s₀ ≠ 0)
    (hne : ∀ a : K, D ≠ a • vecMulVec u v) :
    ∃ (x : P → K) (y : S → K), (x ⬝ᵥ u = 0 ∨ v ⬝ᵥ y = 0) ∧ x ⬝ᵥ D *ᵥ y = 1 := by
  classical
  by_contra h
  have hz (x : P → K) (y : S → K) (ha : x ⬝ᵥ u = 0 ∨ v ⬝ᵥ y = 0) :
      x ⬝ᵥ D *ᵥ y = 0 := by
    by_contra hb
    refine h ⟨(x ⬝ᵥ D *ᵥ y)⁻¹ • x, y, ?_, ?_⟩
    · rcases ha with ha | ha
      · exact .inl (by rw [smul_dotProduct, ha, smul_zero])
      · exact .inr ha
    · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hb]
  have hrow (p : P) (s : S) : u p₀ * D p s = u p * D p₀ s := by
    have he := hz (u p₀ • Pi.single p 1 - u p • Pi.single p₀ 1) (Pi.single s 1)
      (.inl (by simp [sub_dotProduct, smul_dotProduct, mul_comm]))
    simpa [Matrix.mulVec_single_one, sub_dotProduct, smul_dotProduct, sub_eq_zero] using he
  have hcol (s : S) : v s₀ * D p₀ s = v s * D p₀ s₀ := by
    have he := hz (Pi.single p₀ 1) (v s₀ • Pi.single s 1 - v s • Pi.single s₀ 1)
      (.inr (by simp [dotProduct_sub, dotProduct_smul, mul_comm]))
    rw [Matrix.dotProduct_mulVec, Matrix.single_one_vecMul] at he
    simpa [dotProduct_sub, dotProduct_smul, sub_eq_zero] using he
  have he : (u p₀ * v s₀) • D = D p₀ s₀ • vecMulVec u v := by
    ext p s
    simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    calc
      _ = v s₀ * (u p₀ * D p s) := by ac_rfl
      _ = u p * (v s₀ * D p₀ s) := by rw [hrow]; ac_rfl
      _ = _ := by rw [hcol]; ac_rfl
  apply hne ((u p₀ * v s₀)⁻¹ * D p₀ s₀)
  rw [mul_smul, ← he, inv_smul_smul₀ (mul_ne_zero hu hv)]

end Tests

section MatrixBound

variable [Fintype Q] [Fintype I] [DecidableEq I]

/-- The off-diagonal part cannot have a nonzero path of length two.
Consequently the matrix is invertible, even in characteristic two. -/
theorem card_le_of_no_two_step (L : Matrix I Q K) (M : Matrix Q I K)
    (hd : ∀ i, (L * M) i i = 1)
    (hoff : ∀ i j k, i ≠ j → j ≠ k → (L * M) i j = 0 ∨ (L * M) j k = 0) :
    Fintype.card I ≤ Fintype.card Q := by
  let N := L * M - 1
  have hnil : N * N = 0 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst j
      simp [N, hd]
    by_cases hjk : j = k
    · subst k
      simp [N, hd]
    rcases hoff i j k hij hjk with h | h <;> simp [N, hij, hjk, h]
  apply card_le_of_product_one L (M * (1 - N))
  rw [← Matrix.mul_assoc, show L * M = 1 + N from (add_sub_cancel _ _).symm]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, hnil, Matrix.mul_one,
    sub_zero, sub_add_cancel]

end MatrixBound

variable [Fintype P] [Fintype S] [Fintype Q] [DecidableEq I]
    {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

theorem Extracts.diagonal_independent (h : Extracts A B C) (i : I) {j k : I} (hjk : j ≠ k)
    (a : K) : slice B C i i ≠ a • slice B C j k := by
  intro he
  have he' : block B C i i = a • block B C j k := by
    funext t
    exact congrArg (fun M => M t.1 t.2) he
  have hc := h i i i
  rw [he', Matrix.mulVec_smul, h.block_offdiag_ker hjk, smul_zero] at hc
  simp at hc

variable [Fintype I]

theorem Extracts.offdiag_multiple (h : Extracts A B C)
    (hslack : Fintype.card P * Fintype.card S = Fintype.card I + 1)
    {j k : I} (hjk : j ≠ k) (hne : block B C j k ≠ 0)
    {i l : I} (hil : i ≠ l) :
    ∃ a : K, slice B C i l = a • slice B C j k := by
  have hker : finrank K (LinearMap.ker A.mulVecLin) = 1 := by
    have he := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, h.rank_left, Module.finrank_pi,
      Fintype.card_prod, hslack] at he
    exact Nat.add_left_cancel he
  let x : LinearMap.ker A.mulVecLin := ⟨block B C j k, h.block_offdiag_ker hjk⟩
  let y : LinearMap.ker A.mulVecLin := ⟨block B C i l, h.block_offdiag_ker hil⟩
  have hx : x ≠ 0 := fun he => hne (congrArg Subtype.val he)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hker hx y
  refine ⟨a, ?_⟩
  ext p s
  exact congrArg (fun z => z.val (p, s)) ha.symm


/-- A rank-one off-diagonal block spans the whole kernel line. Selecting
one product test for each diagonal block gives a full-rank contraction. -/
theorem Extracts.bound_of_kernel_product (h : Extracts A B C)
    (hslack : Fintype.card P * Fintype.card S = Fintype.card I + 1)
    {j k : I} (hjk : j ≠ k) (hne : block B C j k ≠ 0)
    (hrank : (slice B C j k).rank ≤ 1) :
    Fintype.card I ≤ Fintype.card Q := by
  obtain ⟨u, v, huv⟩ := factors_of_rank_le_one _ hrank
  have hslice : slice B C j k = vecMulVec u v := Matrix.ext huv
  obtain ⟨⟨p₀, s₀⟩, h₀⟩ := Function.ne_iff.mp hne
  have hnz : u p₀ * v s₀ ≠ 0 := by rw [← huv]; exact h₀
  have hu : u p₀ ≠ 0 := left_ne_zero_of_mul hnz
  have hv : v s₀ ≠ 0 := right_ne_zero_of_mul hnz
  choose x y hkill hunit using fun i =>
    separating_test (slice B C i i) u v p₀ s₀ hu hv
      (fun a => by rw [← hslice]; exact h.diagonal_independent i hjk a)
  let L : Matrix I Q K := Matrix.of fun i => x i ᵥ* leg B i
  let M : Matrix Q I K := Matrix.of fun t i => ((leg C i)ᵀ *ᵥ y i) t
  have hem (a b : I) : (L * M) a b = x a ⬝ᵥ slice B C a b *ᵥ y b := by
    rw [slice_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rfl
  have hoff (a b : I) (hab : a ≠ b) (hkill' : x a ⬝ᵥ u = 0 ∨ v ⬝ᵥ y b = 0) :
      (L * M) a b = 0 := by
    obtain ⟨c, hc⟩ := h.offdiag_multiple hslack hjk hne hab
    rw [hem, hc, hslice, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.vecMulVec_mulVec, dotProduct_smul]
    rcases hkill' with hx | hy
    · rw [hx, smul_zero, smul_zero]
    · rw [hy]
      simp
  apply card_le_of_no_two_step L M
  · intro i
    rw [hem, hunit]
  · intro a b c hab hbc
    rcases hkill b with hx | hy
    · exact .inr (hoff b c hbc (.inl hx))
    · exact .inl (hoff a b hab (.inr hy))

/-- One dimension of slack cannot help when the local rank bound rules
out a rank-two off-diagonal block. -/
theorem Extracts.one_slack_bound (h : Extracts A B C)
    (hslack : Fintype.card P * Fintype.card S = Fintype.card I + 1)
    (hsmall : 1 + Fintype.card P * Fintype.card S + Fintype.card Q * Fintype.card S <
      Fintype.card S * 2 + 2 * Fintype.card I) :
    Fintype.card I ≤ Fintype.card Q := by
  by_cases hz : ∀ j k, j ≠ k → block B C j k = 0
  · exact h.split_bound hz
  push Not at hz
  obtain ⟨j, k, hjk, hne⟩ := hz
  exact h.bound_of_kernel_product hslack hjk hne (h.slice_rank_le_one hsmall j k)

/-- Numerical form of the one-slack obstruction. -/
theorem Supports.one_slack_bound {p s q r : ℕ} (h : Supports K p s q r)
    (hslack : p * s = r + 1) (hsmall : 1 + p * s + q * s < s * 2 + 2 * r) : r ≤ q := by
  obtain ⟨_, _, _, he⟩ := h
  simpa using he.one_slack_bound (by simpa) (by simpa)

/-- A two-dimensional bond on every side cannot extract GHZ of level three. -/
theorem not_supports_222_3 (K : Type*) [Field K] : ¬ Supports K 2 2 2 3 :=
  fun h => (by decide : ¬ (3 : ℕ) ≤ 2) (h.one_slack_bound rfl (by decide))

/-- The orientation with the two-dimensional leg indexed by `S` gives the
stronger of the two local rank bounds. -/
theorem not_supports_233_5 (K : Type*) [Field K] : ¬ Supports K 2 3 3 5 :=
  fun h => (by decide : ¬ (5 : ℕ) ≤ 3) (h.swapPS.one_slack_bound rfl (by decide))

end QGCT.TensorPricing.Triangle
