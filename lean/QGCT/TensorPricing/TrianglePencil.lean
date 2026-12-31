module

public import QGCT.TensorPricing.TriangleSlack
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Removing the local rank condition for one dimension of slack

When a kernel generator `E` has rank at least two, every matrix `D` outside
its span has a vector `y` for which `D y` and `E y` are independent. The
witnesses may vary with `D`. To run the tests simultaneously, use a formal
column of indeterminates over the ground field. Each diagonal test is then
a nonzero polynomial, so their product is nonzero even over a finite field.

The remaining case, a rank-one kernel generator, uses the square-zero
argument of `TriangleSlack`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I : Type*} [Field K]

section Dependence

/-- Vanishing of the two-column minors. This also allows a zero column. -/
private def Aligned (x y : P → K) : Prop := ∀ p q, x p * y q = x q * y p

private theorem Aligned.symm {x y : P → K} (h : Aligned x y) : Aligned y x := by
  intro p q
  rw [mul_comm, h, mul_comm]

private theorem Aligned.multiple {x y : P → K} (h : Aligned x y) (hy : y ≠ 0) :
    ∃ a : K, x = a • y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  refine ⟨x i / y i, ?_⟩
  funext j
  apply mul_right_cancel₀ hi
  rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, div_mul_cancel₀ _ hi, h]

private theorem Aligned.trans {x y z : P → K} (h : Aligned x y) (hy : y ≠ 0)
    (g : Aligned y z) : Aligned x z := by
  obtain ⟨a, rfl⟩ := h.multiple hy
  intro p q
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, g p q]

private theorem Aligned.cancel {x y z : P → K} (h : Aligned x (y + z))
    (g : Aligned x y) : Aligned x z := by
  intro p q
  have he := h p q
  simp only [Pi.add_apply, mul_add, g p q] at he
  exact add_left_cancel he

variable [Fintype S]

private theorem rank_le_one_of_aligned (D E : Matrix P S K) (hE : E ≠ 0)
    (hD : ∀ a : K, D ≠ a • E)
    (h : ∀ y : S → K, Aligned (D *ᵥ y) (E *ᵥ y)) : E.rank ≤ 1 := by
  classical
  obtain ⟨y₀, h₀⟩ : ∃ y₀, E *ᵥ y₀ ≠ 0 := by
    by_contra! hz
    exact hE (Matrix.mulVecLin_injective (LinearMap.ext fun y => by
      rw [Matrix.mulVecLin_apply, hz, Matrix.mulVecLin_zero, LinearMap.zero_apply]))
  obtain ⟨a, ha⟩ := (h y₀).multiple h₀
  let F := D - a • E
  have hF₀ : F *ᵥ y₀ = 0 := by
    simp only [F, Matrix.sub_mulVec, Matrix.smul_mulVec, ha, sub_self]
  have hF (y : S → K) : Aligned (F *ᵥ y) (E *ᵥ y) := by
    intro p q
    simp only [F, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, h y p q]
    rw [mul_right_comm a]
  have hall (y : S → K) : Aligned (F *ᵥ y) (E *ᵥ y₀) := by
    have he := hF (y + y₀)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hF₀, add_zero] at he
    exact he.cancel (hF y)
  obtain ⟨y₁, h₁⟩ : ∃ y₁, F *ᵥ y₁ ≠ 0 := by
    by_contra! hz
    have he : F = 0 := Matrix.mulVecLin_injective (LinearMap.ext fun y => by
      rw [Matrix.mulVecLin_apply, hz, Matrix.mulVecLin_zero, LinearMap.zero_apply])
    exact hD a (sub_eq_zero.mp he)
  have hcol (y : S → K) : Aligned (E *ᵥ y) (E *ᵥ y₀) := by
    by_cases hzero : F *ᵥ y = 0
    · have he := hF (y₁ + y)
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hzero, add_zero] at he
      exact (he.cancel (hF y₁)).symm.trans h₁ (hall y₁)
    · exact (hF y).symm.trans hzero (hall y)
  choose v hv using fun s => (hcol (Pi.single s 1)).multiple h₀
  have he : E = vecMulVec (E *ᵥ y₀) v := by
    ext p s
    have hp := congrFun (hv s) p
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hp
    exact hp
  exact he ▸ Matrix.rank_vecMulVec_le _ _

/-- A two-dimensional matrix pencil can have dependent evaluations at
every vector only if its image lies on one fixed line. -/
theorem exists_separating_minor (D E : Matrix P S K) (hE : 1 < E.rank)
    (hD : ∀ a : K, D ≠ a • E) :
    ∃ (y : S → K) (p q : P),
      (D *ᵥ y) p * (E *ᵥ y) q ≠ (D *ᵥ y) q * (E *ᵥ y) p := by
  have hne : E ≠ 0 := by
    rintro rfl
    simp at hE
  by_contra! h
  exact hE.not_ge (rank_le_one_of_aligned D E hne hD h)

end Dependence


section ProductTests

variable {T : Type*} [CommRing T] [IsDomain T] [Fintype P] [Fintype S] [Fintype Q] [Fintype I]

/-- Mixed product tests into any integral domain certify a diagonal minor
with nonzero determinant. No numerical specialization is required. -/
theorem card_le_of_cross_tests (φ : K →+* T) (B : Matrix I (P × Q) K)
    (C : Matrix I (S × Q) K) (x : I → P → T) (y : I → S → T)
    (hd : ∀ i, x i ⬝ᵥ (slice B C i i).map φ *ᵥ y i ≠ 0)
    (hoff : ∀ i j, i ≠ j → x i ⬝ᵥ (slice B C i j).map φ *ᵥ y j = 0) :
    Fintype.card I ≤ Fintype.card Q := by
  classical
  let L : Matrix I Q T := Matrix.of fun i => x i ᵥ* (leg B i).map φ
  let M : Matrix Q I T := Matrix.of fun t j => (((leg C j)ᵀ.map φ) *ᵥ y j) t
  have hem (i j : I) : (L * M) i j = x i ⬝ᵥ (slice B C i j).map φ *ᵥ y j := by
    rw [slice_eq_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rfl
  have he : L * M = diagonal fun i => x i ⬝ᵥ (slice B C i i).map φ *ᵥ y i := by
    ext i j
    rw [hem, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · rw [ite_eq_right hij, hoff i j hij]
  have hnz : (L * M).det ≠ 0 := by
    rw [he, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Matrix.rank_of_det_ne_zero hnz]
  exact (Matrix.rank_mul_le_left L M).trans L.rank_le_card_width

end ProductTests

section FormalColumn

variable [Fintype S]

/-- The generic column of the matrix, with one variable per basis vector. -/
noncomputable def formalColumn (D : Matrix P S K) : P → MvPolynomial S K :=
  (D.map (MvPolynomial.C (σ := S))) *ᵥ MvPolynomial.X

@[simp] theorem eval_formalColumn (D : Matrix P S K) (y : S → K) (p : P) :
    MvPolynomial.eval y (formalColumn D p) = (D *ᵥ y) p := by
  simp [formalColumn, Matrix.mulVec, dotProduct]

theorem formalColumn_smul (D : Matrix P S K) (a : K) :
    formalColumn (a • D) = MvPolynomial.C (σ := S) a • formalColumn D := by
  have he : (a • D).map (MvPolynomial.C (σ := S)) =
      MvPolynomial.C (σ := S) a • D.map (MvPolynomial.C (σ := S)) := by
    ext p s
    simp
  rw [formalColumn, he, Matrix.smul_mulVec, formalColumn]

variable [Fintype P]

/-- The test row for a mixed minor vanishes on the generator and detects
the diagonal block by a polynomial with a certified nonzero evaluation. -/
theorem exists_formal_test (D E : Matrix P S K) (hE : 1 < E.rank)
    (hD : ∀ a : K, D ≠ a • E) :
    ∃ x : P → MvPolynomial S K, x ⬝ᵥ formalColumn D ≠ 0 ∧ x ⬝ᵥ formalColumn E = 0 := by
  classical
  obtain ⟨y, p, q, hneq⟩ := exists_separating_minor D E hE hD
  refine ⟨Pi.single p (formalColumn E q) - Pi.single q (formalColumn E p), ?_, ?_⟩
  · rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    intro he
    have hh := congrArg (MvPolynomial.eval y) he
    simp only [map_sub, map_mul, eval_formalColumn, map_zero, sub_eq_zero] at hh
    exact hneq ((mul_comm _ _).trans (hh.trans (mul_comm _ _)))
  · rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self]

end FormalColumn

variable [Fintype P] [Fintype S] [Fintype Q] [Fintype I] [DecidableEq I]
    {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

/-- If the kernel line has rank at least two, the formal column simultaneously
separates every diagonal block from that line. -/
theorem Extracts.bound_of_kernel_rank_gt_one (h : Extracts A B C)
    (hslack : Fintype.card P * Fintype.card S = Fintype.card I + 1)
    {j k : I} (hjk : j ≠ k) (hne : block B C j k ≠ 0)
    (hrank : 1 < (slice B C j k).rank) : Fintype.card I ≤ Fintype.card Q := by
  choose x hdiag hker using fun i =>
    exists_formal_test (slice B C i i) (slice B C j k) hrank (h.diagonal_independent i hjk)
  apply card_le_of_cross_tests MvPolynomial.C B C x (fun _ => MvPolynomial.X) hdiag
  intro i l hil
  obtain ⟨a, ha⟩ := h.offdiag_multiple hslack hjk hne hil
  change x i ⬝ᵥ formalColumn (slice B C i l) = 0
  rw [ha, formalColumn_smul, dotProduct_smul, hker, smul_zero]

/-- The full split-vertex bound survives one dimension of slack, over every
field and with no additional inequalities on the three bond dimensions. -/
theorem Extracts.one_slack (h : Extracts A B C)
    (hslack : Fintype.card P * Fintype.card S = Fintype.card I + 1) :
    Fintype.card I ≤ Fintype.card Q := by
  by_cases hz : ∀ j k, j ≠ k → block B C j k = 0
  · exact h.split_bound hz
  push Not at hz
  obtain ⟨j, k, hjk, hne⟩ := hz
  rcases le_or_gt (slice B C j k).rank 1 with hr | hr
  · exact h.bound_of_kernel_product hslack hjk hne hr
  · exact h.bound_of_kernel_rank_gt_one hslack hjk hne hr

theorem Supports.one_slack {p s q r : ℕ} (h : Supports K p s q r) (hslack : p * s = r + 1) :
    r ≤ q := by
  obtain ⟨_, _, _, he⟩ := h
  simpa using he.one_slack (by simpa)

/-- Sharp quantitative criterion at the first two levels below the cut. -/
theorem supports_near_saturated_iff (K : Type*) [Field K] {p s q r : ℕ}
    (hlo : r ≤ p * s) (hhi : p * s ≤ r + 1) :
    Supports K p s q r ↔ r ≤ q := by
  refine ⟨fun h => ?_, supports_of_le K hlo⟩
  rcases Nat.eq_or_lt_of_le hlo with he | hlt
  · exact h.saturated he
  · exact h.one_slack (by omega)

theorem not_supports_234_5 (K : Type*) [Field K] : ¬ Supports K 2 3 4 5 :=
  fun h => (by decide : ¬ (5 : ℕ) ≤ 4) (h.one_slack rfl)

end QGCT.TensorPricing.Triangle
