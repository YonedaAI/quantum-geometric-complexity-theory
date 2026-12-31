module

public import QGCT.TensorPricing.TrianglePencil

/-!
# Ordered product tests for arbitrary terminal kernels

Fix the first terminal map `A`. Test its two input legs by pairs of vectors
over an integral domain containing the ground field. The test family can
have any linearly ordered set of levels. Require that a row test at a given
level and a column test at that or any earlier level annihilate the kernel
of `A`. The codimension of the subspace invisible to the paired tests is
then at most the dimension of the opposite bond.

The family of tests need not be finite. Only the labels on the extracted
GHZ tensor and the bond bases are finite.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset Module

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I T J W : Type*} [Field K] [CommRing T] [IsDomain T]

section Triangular

variable [Fintype I] [DecidableEq I] [LinearOrder W]

/-- Equal levels are allowed when each level has diagonal internal block. -/
theorem triangular_det_ne_zero (M : Matrix I I T) (w : I → W)
    (hd : ∀ i, M i i ≠ 0) (ho : ∀ i j, i ≠ j → w j ≤ w i → M i j = 0) :
    M.det ≠ 0 := by
  have ht : M.BlockTriangular w := by
    intro i j hij
    exact ho i j (fun he => hij.ne (he ▸ rfl)) hij.le
  rw [ht.det]
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  have he : M.toSquareBlock w a =
      diagonal fun i : {i // w i = a} => M i.val i.val := by
    ext i j
    rw [Matrix.toSquareBlock_def, Matrix.toBlock_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · rw [ite_eq_right h, ho _ _ (fun he => h (Subtype.ext he))
        ((j.property.trans i.property.symm).le)]
  rw [he, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i.val

end Triangular

variable [Fintype P] [Fintype S]

/-- Evaluate the row/column pair against a two-leg input vector. -/
def probe (φ : K →+* T) (x : P → T) (y : S → T) (d : P × S → K) : T :=
  ∑ p, ∑ s, x p * (φ (d (p,s)) * y s)

omit [IsDomain T] in
theorem probe_matrix (φ : K →+* T) (x : P → T) (y : S → T) (D : Matrix P S K) :
    probe φ x y (fun z => D z.1 z.2) = x ⬝ᵥ D.map φ *ᵥ y := by
  simp [probe, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Admissibility of a mixed test depends only on the first local map. -/
def KillsKernel (A : Matrix I (P × S) K) (φ : K →+* T) (x : P → T) (y : S → T) : Prop :=
  ∀ d : P × S → K, A *ᵥ d = 0 → probe φ x y d = 0

/-- The common nullspace over the ground field of a family of product tests. -/
def undetected (φ : K →+* T) (x : J → P → T) (y : J → S → T) :
    Submodule K (P × S → K) where
  carrier := {d | ∀ j, probe φ (x j) (y j) d = 0}
  zero_mem' := by
    intro j
    simp [probe]
  add_mem' := by
    intro d e hd he j
    have ha : probe φ (x j) (y j) (d + e) =
        probe φ (x j) (y j) d + probe φ (x j) (y j) e := by
      simp only [probe, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
    rw [ha, hd j, he j, add_zero]
  smul_mem' := by
    intro a d hd j
    have hs : probe φ (x j) (y j) (a • d) = φ a * probe φ (x j) (y j) d := by
      simp only [probe, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro s _
      ac_rfl
    rw [hs, hd j, mul_zero]

variable [Fintype Q] [Fintype I] [DecidableEq I]
    {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

omit [Fintype I] in
theorem Extracts.undetected_card_le (h : Extracts A B C)
    (U : Submodule K (P × S → K)) [Fintype {i // block B C i i ∈ U}] :
    Fintype.card {i // block B C i i ∈ U} ≤ finrank K (U.map A.mulVecLin) := by
  let e : {i // block B C i i ∈ U} → I := Subtype.val
  have hli := (Pi.linearIndependent_single_one I K).comp e Subtype.val_injective
  rw [← finrank_span_eq_card hli]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨block B C i.val i.val, i.property, ?_⟩
  funext j
  change (A *ᵥ block B C i.val i.val) j = (Pi.single i.val (1 : K) : I → K) j
  rw [h]
  simp [Pi.single_apply]

variable [LinearOrder W]

open scoped Classical in
/-- Select one witnessing test per visible GHZ label. All the selected
vectors on the other two terminals still factor through the opposite bond. -/
theorem Extracts.detected_card_le (h : Extracts A B C)
    (φ : K →+* T) (x : J → P → T) (y : J → S → T) (w : J → W)
    (ht : ∀ a b, w b ≤ w a → KillsKernel A φ (x a) (y b)) :
    Fintype.card {i // block B C i i ∉ undetected φ x y} ≤ Fintype.card Q := by
  classical
  let V := {i // block B C i i ∉ undetected φ x y}
  have hd (i : V) : ∃ j, probe φ (x j) (y j) (block B C i.val i.val) ≠ 0 := by
    by_contra! hnone
    exact i.property hnone
  choose a ha using hd
  let L : Matrix V Q T := Matrix.of fun i => x (a i) ᵥ* (leg B i.val).map φ
  let M : Matrix Q V T := Matrix.of fun t j => (((leg C j.val)ᵀ.map φ) *ᵥ y (a j)) t
  have hem (i j : V) :
      (L * M) i j = probe φ (x (a i)) (y (a j)) (block B C i.val j.val) := by
    change (L * M) i j =
      probe φ (x (a i)) (y (a j)) (fun z => slice B C i.val j.val z.1 z.2)
    rw [probe_matrix, slice_eq_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    rfl
  have hnz : (L * M).det ≠ 0 := by
    apply triangular_det_ne_zero _ (fun i => w (a i))
    · intro i
      rw [hem]
      exact ha i
    · intro i j hij hw
      rw [hem]
      exact ht _ _ hw _ (h.block_offdiag_ker (fun he => hij (Subtype.ext he)))
  have hr : Fintype.card V ≤ Fintype.card Q := by
    rw [← Matrix.rank_of_det_ne_zero hnz]
    exact (Matrix.rank_mul_le_left L M).trans L.rank_le_card_width
  exact hr

/-- At least `r − q` independent output coordinates come from inputs unseen
by the test family, even after taking the quotient by the terminal kernel. -/
theorem Extracts.ordered_test_bound (h : Extracts A B C)
    (φ : K →+* T) (x : J → P → T) (y : J → S → T) (w : J → W)
    (ht : ∀ a b, w b ≤ w a → KillsKernel A φ (x a) (y b)) :
    Fintype.card I ≤ Fintype.card Q + finrank K ((undetected φ x y).map A.mulVecLin) := by
  classical
  have hd := h.detected_card_le φ x y w ht
  have hu := h.undetected_card_le (undetected φ x y)
  rw [Fintype.card_subtype_compl (fun i => block B C i i ∈ undetected φ x y)] at hd
  omega

/-- Equivalently, the test codimension in the whole input space is at
most the opposite bond dimension. -/
theorem Extracts.ordered_test_codimension (h : Extracts A B C)
    (φ : K →+* T) (x : J → P → T) (y : J → S → T) (w : J → W)
    (ht : ∀ a b, w b ≤ w a → KillsKernel A φ (x a) (y b)) :
    Fintype.card P * Fintype.card S ≤ Fintype.card Q + finrank K (undetected φ x y) := by
  have hk : LinearMap.ker A.mulVecLin ≤ undetected φ x y := by
    intro d hd j
    exact ht j j le_rfl d hd
  have hs := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin.domRestrict (undetected φ x y))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hk).finrank_eq] at hs
  have ha := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, h.rank_left, Module.finrank_pi, Fintype.card_prod] at ha
  have hb := h.ordered_test_bound φ x y w ht
  omega

end QGCT.TensorPricing.Triangle
