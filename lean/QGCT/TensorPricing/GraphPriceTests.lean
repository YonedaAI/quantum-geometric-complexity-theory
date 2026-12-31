module

public import QGCT.TensorPricing.GraphMenu

/-!
# Optimal binary network tests for matrix rank over any field

Tensor with one auxiliary matrix and minimize binary edge charges
over every finite network realizing the resulting matrix. For ranks
in 1 through d a fixed menu of floor(d/2) auxiliary identity matrices
suffices, and even arbitrary rectangular auxiliary matrices require
at least that many choices.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Kronecker

namespace QGCT.TensorPricing

namespace Context

variable {P K X Y U V I : Type*} [PseudoMetricSpace P] [Field K]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {a b : P} {d : ℕ}

/-- The price of a product pays for all tensors jointly. -/
def cost (a b : P) (M : Matrix X Y K) (A : Matrix U V K) : ℝ :=
  sInf (binaryNetworkPrices a b (M ⊗ₖ A))

theorem attained (a b : P) (M : Matrix X Y K) (A : Matrix U V K) :
    IsLeast (binaryNetworkPrices a b (M ⊗ₖ A)) (cost a b M A) := by
  rw [cost,(optimal_binaryNetworkPrice ..).csInf_eq]
  exact optimal_binaryNetworkPrice ..

theorem formula (a b : P) (M : Matrix X Y K) (A : Matrix U V K) :
    cost a b M A = dist a b * bits M.rank A.rank := by
  rw [cost,(optimal_binaryNetworkPrice ..).csInf_eq,rank_kronecker]
  rfl

def reading (a b : P) (M : Matrix X Y K) (q : ℕ) :=
  cost a b M (1 : Matrix (Fin q) (Fin q) K)

theorem reading_eq (a b : P) (M : Matrix X Y K) (q : ℕ) :
    reading a b M q = dist a b * bits M.rank q := by
  rw [reading,formula,rank_one,Fintype.card_fin]

theorem reading_step (hab : 0 < dist a b) (M : Matrix X Y K) (N : Matrix U V K) (q : ℕ) :
    reading a b M q + dist a b ≤ reading a b N q ↔ bits M.rank q < bits N.rank q := by
  rw [reading_eq,reading_eq,← mul_add_one,mul_le_mul_iff_right₀ hab,← Nat.cast_succ,
    Nat.cast_le,Nat.succ_le_iff]

theorem rank_iff (hab : 0 < dist a b) {M : Matrix X Y K} {N : Matrix U V K}
    (hr : 0 < M.rank) (hd : N.rank ≤ d) :
    M.rank < N.rank ↔ ∃ q ∈ menu d, reading a b M q + dist a b ≤ reading a b N q := by
  simp only [reading_step hab]
  exact rank_test hr hd

theorem calibrated (hab : 0 < dist a b) {M : Matrix X Y K} {N : Matrix U V K}
    (hr : 0 < M.rank) : M.rank < N.rank ↔
      reading a b M (calibration M.rank) + dist a b ≤ reading a b N (calibration M.rank) := by
  rw [reading_step hab]
  exact ⟨cutoff hr,fun h => lt_of_not_ge fun hn => h.not_ge (bits_mono hn _)⟩

/-- Arbitrary auxiliary choices, with independent rectangular index
types. The hypothesis need only distinguish consecutive identities. -/
theorem necessary [Fintype I] {R C : I → Type*} [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
    (A : ∀ i, Matrix (R i) (C i) K)
    (h : ∀ r, 0 < r → r < d → ∃ i,
      cost a b (1 : Matrix (Fin r) (Fin r) K) (A i) ≠
        cost a b (1 : Matrix (Fin (r+1)) (Fin (r+1)) K) (A i)) :
    d/2 ≤ Fintype.card I := by
  let Q := univ.image fun i => (A i).rank
  have hh : Separates d Q := by
    intro r hr hd
    obtain ⟨i,hi⟩ := h r hr hd
    simp only [formula,rank_one,Fintype.card_fin] at hi
    refine ⟨(A i).rank,mem_image_of_mem _ (mem_univ i),?_⟩
    exact lt_of_le_of_ne (bits_mono (Nat.le_succ r) _) (fun he => hi (by rw [he]))
  exact hh.minimum.trans (card_image_le.trans_eq card_univ)

end Context

end QGCT.TensorPricing
