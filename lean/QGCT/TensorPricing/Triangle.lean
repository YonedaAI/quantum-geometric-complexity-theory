module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Prod

/-!
# Exact GHZ extraction from a triangle

The three bond bases are `P, S, Q`. The three output maps have input
bases `P × S, P × Q, S × Q` respectively. They are arbitrary matrices over
a field. The target is the three-party diagonal tensor on a basis `I`.

The setup also describes a network grouped into three parts, provided
their contracted maps have these input and output spaces. All identities
here concern exact tensor restrictions, without taking closures.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I : Type*}

/-- Reorder the two legs at a vertex. -/
def flip (M : Matrix I (P × S) K) : Matrix I (S × P) K :=
  Matrix.of fun i x => M i (x.2, x.1)

@[simp] theorem flip_apply (M : Matrix I (P × S) K) (i : I) (s : S) (p : P) :
    flip M i (s, p) = M i (p, s) := rfl

@[simp] theorem flip_flip (M : Matrix I (P × S) K) : flip (flip M) = M := rfl

variable [Field K] [Fintype P] [Fintype S] [Fintype Q]
    [DecidableEq I]

/-- Contract the bond opposite the first terminal, leaving its two legs open. -/
def block (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) (j k : I) : P × S → K :=
  fun x => ∑ t, B j (x.1, t) * C k (x.2, t)

/-- Exact contraction of all three local maps to the diagonal target. -/
def Extracts (A : Matrix I (P × S) K) (B : Matrix I (P × Q) K)
    (C : Matrix I (S × Q) K) : Prop :=
  ∀ i j k, (A *ᵥ block B C j k) i = if i = j ∧ i = k then 1 else 0

/-- Support at dimensions `p, s, q`, with target level `r`. -/
def Supports (K : Type*) [Field K] (p s q r : ℕ) : Prop :=
  ∃ (A : Matrix (Fin r) (Fin p × Fin s) K)
    (B : Matrix (Fin r) (Fin p × Fin q) K)
    (C : Matrix (Fin r) (Fin s × Fin q) K), Extracts A B C

/-- The residual diagonal blocks as columns. -/
def diagonalBlocks (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) :
    Matrix (P × S) I K :=
  Matrix.of fun x j => block B C j j x

variable {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

omit [DecidableEq I] in
/-- The coordinate equation really sums over one index per bond. -/
theorem expansion (A : Matrix I (P × S) K) (B : Matrix I (P × Q) K)
    (C : Matrix I (S × Q) K) (i j k : I) :
    (A *ᵥ block B C j k) i = ∑ p, ∑ s, ∑ t, A i (p,s) * (B j (p,t) * C k (s,t)) := by
  simp [Matrix.mulVec, dotProduct, block, Fintype.sum_prod_type, Finset.mul_sum]

theorem Extracts.swapPS (h : Extracts A B C) : Extracts (flip A) C B := by
  intro i j k
  have he := h i k j
  rw [expansion] at he ⊢
  rw [sum_comm]
  simpa only [flip_apply, mul_comm, and_comm] using he

theorem Extracts.swapSQ (h : Extracts A B C) : Extracts B A (flip C) := by
  intro i j k
  have he := h j i k
  rw [expansion] at he ⊢
  have ht : (i = j ∧ i = k) ↔ (j = i ∧ j = k) := by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₁.symm.trans h₂⟩
  simp only [ht]
  rw [← he]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp only [flip_apply, mul_left_comm]

/-- The diagonal GHZ entries already force a right inverse at every terminal. -/
theorem Extracts.right_inverse (h : Extracts A B C) : A * diagonalBlocks B C = 1 := by
  ext i j
  simpa [Matrix.mul_apply, diagonalBlocks, Matrix.mulVec, dotProduct, Matrix.one_apply]
    using h i j j

theorem Extracts.block_offdiag_ker (h : Extracts A B C) {j k : I} (hne : j ≠ k) :
    A *ᵥ block B C j k = 0 := by
  funext i
  rw [h i j k, ite_eq_right (fun he => hne (he.1.symm.trans he.2))]
  rfl

theorem Extracts.diag_ne_zero (h : Extracts A B C) (i : I) : block B C i i ≠ 0 := by
  intro hzero
  have he := h i i i
  simp [hzero] at he

variable [Fintype I]

theorem Extracts.rank_left (h : Extracts A B C) : A.rank = Fintype.card I := by
  refine le_antisymm A.rank_le_card_height ?_
  simpa only [h.right_inverse, Matrix.rank_one] using
    Matrix.rank_mul_le_left A (diagonalBlocks B C)

theorem Extracts.cut (h : Extracts A B C) :
    Fintype.card I ≤ Fintype.card P * Fintype.card S := by
  rw [← h.rank_left, ← Fintype.card_prod]
  exact A.rank_le_card_width

/-- At saturation the off-diagonal blocks themselves vanish. -/
theorem Extracts.offdiag_zero (h : Extracts A B C)
    (hsat : Fintype.card I = Fintype.card P * Fintype.card S)
    {j k : I} (hne : j ≠ k) : block B C j k = 0 := by
  classical
  rw [← Fintype.card_prod] at hsat
  have hi := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hsat).mp h.right_inverse
  calc
    _ = (diagonalBlocks B C * A) *ᵥ block B C j k := by rw [hi, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, h.block_offdiag_ker hne, mulVec_zero]

/-- A matrix factoring through `Q` and admitting a right inverse needs at
least `card I` intermediate coordinates. -/
theorem card_le_of_product_one (L : Matrix I Q K) (M : Matrix Q I K) (h : L * M = 1) :
    Fintype.card I ≤ Fintype.card Q := by
  have he := Matrix.rank_mul_le_left L M
  rw [h, Matrix.rank_one] at he
  exact he.trans L.rank_le_card_width

/-- A nonzero entry in each diagonal block yields a full diagonal minor of
the flattening whenever all off-diagonal blocks vanish. -/
theorem Extracts.split_bound (h : Extracts A B C)
    (hoff : ∀ j k, j ≠ k → block B C j k = 0) :
    Fintype.card I ≤ Fintype.card Q := by
  choose x hx using fun i => Function.ne_iff.mp (h.diag_ne_zero i)
  let L : Matrix I Q K := Matrix.of fun i t =>
    (block B C i i (x i))⁻¹ * B i ((x i).1, t)
  let M : Matrix Q I K := Matrix.of fun t i => C i ((x i).2, t)
  apply card_le_of_product_one L M
  ext i j
  simp only [Matrix.mul_apply, L, M, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  change (block B C i i (x i))⁻¹ * block B C i j ((x i).1, (x j).2) = _
  by_cases he : i = j
  · subst j
    rw [Prod.mk.eta, inv_mul_cancel₀ (hx i), Matrix.one_apply_eq]
  · simp [hoff i j he, he]

/-- Split-vertex obstruction. A saturated terminal cannot supply capacity
between the other two parts of the network. -/
theorem Extracts.saturated (h : Extracts A B C)
    (hsat : Fintype.card I = Fintype.card P * Fintype.card S) :
    Fintype.card I ≤ Fintype.card Q :=
  h.split_bound fun _ _ hne => h.offdiag_zero hsat hne


omit [Fintype I] in
/-- Send the output index along the opposite bond. This construction also
works below saturation whenever both required injections exist. -/
theorem extracts_of_embeddings (K : Type*) [Field K]
    (a : I ↪ P × S) (b : I ↪ Q) :
    ∃ (A : Matrix I (P × S) K) (B : Matrix I (P × Q) K)
      (C : Matrix I (S × Q) K), Extracts A B C := by
  classical
  let A : Matrix I (P × S) K := Matrix.of fun i x => if x = a i then 1 else 0
  let B : Matrix I (P × Q) K :=
    Matrix.of fun j x => if x.2 = b j then if x.1 = (a j).1 then 1 else 0 else 0
  let C : Matrix I (S × Q) K :=
    Matrix.of fun k x => if x.2 = b k then if x.1 = (a k).2 then 1 else 0 else 0
  refine ⟨A, B, C, ?_⟩
  intro i j k
  have hv : (A *ᵥ block B C j k) i = block B C j k (a i) := by
    simp [A, Matrix.mulVec, dotProduct, ite_mul]
  rw [hv]
  unfold block
  rw [Finset.sum_eq_single (b j)]
  · by_cases hj : j = k
    · subst k
      by_cases hi : i = j
      · subst j
        simp [B, C]
      · have hne : ¬ ((a i).1 = (a j).1 ∧ (a i).2 = (a j).2) :=
          fun he => hi (a.injective (Prod.ext he.1 he.2))
        by_cases hp : (a i).1 = (a j).1
        · simp [B, C, hp, hi, show (a i).2 ≠ (a j).2 from fun hs => hne ⟨hp, hs⟩]
        · simp [B, C, hp, hi]
    · have hne : ¬ (i = j ∧ i = k) := fun he => hj (he.1.symm.trans he.2)
      simp [B, C, hj, hne]
  · intro t _ ht
    simp [B, ht]
  · simp

section Dimensions

variable {p s q r : ℕ}

theorem Supports.swapPS (h : Supports K p s q r) : Supports K s p q r := by
  obtain ⟨A, B, C, he⟩ := h
  exact ⟨flip A, C, B, he.swapPS⟩

theorem Supports.swapSQ (h : Supports K p s q r) : Supports K p q s r := by
  obtain ⟨A, B, C, he⟩ := h
  exact ⟨B, A, flip C, he.swapSQ⟩

theorem Supports.cut (h : Supports K p s q r) : r ≤ p * s := by
  obtain ⟨_, _, _, he⟩ := h
  simpa using he.cut

theorem Supports.saturated (h : Supports K p s q r) (hsat : r = p * s) : r ≤ q := by
  obtain ⟨_, _, _, he⟩ := h
  simpa using he.saturated (by simpa)

theorem supports_of_le (K : Type*) [Field K] (ha : r ≤ p * s) (hb : r ≤ q) :
    Supports K p s q r := by
  obtain ⟨a⟩ : Nonempty (Fin r ↪ Fin p × Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨b⟩ : Nonempty (Fin r ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  exact extracts_of_embeddings K a b

/-- Sharp threshold for a triangle with a saturated terminal. -/
theorem supports_saturated_iff (K : Type*) [Field K] (p s q : ℕ) :
    Supports K p s q (p * s) ↔ p * s ≤ q :=
  ⟨fun h => h.saturated rfl, supports_of_le K le_rfl⟩

end Dimensions

end QGCT.TensorPricing.Triangle
