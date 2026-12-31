module

public import QGCT.Quantum.TensorRank

/-!
# Open tensor contractions with a bipartite cut

The index T records the complete tuple of crossing bond labels. Fixing
it separates a left matrix depending only on x from a right matrix
depending only on y. The external legs can have arbitrary dimensions.
Linking two contractions pairs the bond tuples. No positivity,
normalization or reversibility is needed for the dimension bound.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace QGCT.Quantum.TensorCut

structure Section (K X Y A B C D T : Type*) where
  left : X → T → Matrix C A K
  right : Y → T → Matrix B D K

namespace Section

variable {K X Y A B C D E F T S : Type*} [Field K]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype T] [Fintype S]
    (U : Section K X Y A B C D T) (V : Section K X Y C D E F S)

def act (x : X) (y : Y) (M : Matrix A B K) : Matrix C D K :=
  ∑ t, U.left x t * M * U.right y t

def thenDo : Section K X Y A B E F (S × T) where
  left x p := V.left x p.1 * U.left x p.2
  right y p := U.right y p.2 * V.right y p.1

theorem act_then (x : X) (y : Y) (M : Matrix A B K) :
    (U.thenDo V).act x y M = V.act x y (U.act x y M) := by
  simp only [act,thenDo,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [Fintype C] [Fintype D] in
theorem act_zero (x : X) (y : Y) : U.act x y 0 = 0 := by simp [act]

omit [Fintype C] [Fintype D] in
theorem act_smul (x : X) (y : Y) (a : K) (M : Matrix A B K) :
    U.act x y (a • M) = a • U.act x y M := by
  simp only [act,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def flatten (M : Matrix A B K) : Matrix (X × C) (Y × D) K :=
  Matrix.of fun i j => U.act i.1 j.1 M i.2 j.2

omit [Fintype C] in
theorem flatten_rank [Fintype Y] (M : Matrix A B K) :
    (U.flatten M).rank ≤ Fintype.card T * M.rank := by
  obtain ⟨L,R,_,_,h,_⟩ := resolution M
  let P : Matrix (X × C) (T × Fin M.rank) K :=
    Matrix.of fun i t => (U.left i.1 t.1 * L) i.2 t.2
  let Q : Matrix (T × Fin M.rank) (Y × D) K :=
    Matrix.of fun t j => (R * U.right j.1 t.1) t.2 j.2
  have he : U.flatten M = P * Q := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [flatten,act,Matrix.of_apply,Matrix.sum_apply,
      Fintype.sum_prod_type,P,Q]
    apply sum_congr rfl
    intro t _
    rw [← Matrix.mul_apply, Matrix.mul_assoc _ L _, ← Matrix.mul_assoc L, h, Matrix.mul_assoc]
  rw [he]
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    (rank_mul_le_left P Q).trans (rank_le_card_width _)

theorem retained_rank [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
    (W : Section K X Y A B E F T)
    (M : Matrix A B K) (N : Matrix E F K) (G : Matrix X Y K)
    (h : ∀ x y, W.act x y M = G x y • N) :
    G.rank * N.rank ≤ Fintype.card T * M.rank := by
  have he : W.flatten M = G ⊗ₖ N := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp [flatten,h]
  simpa only [he,kronecker_rank] using W.flatten_rank M

theorem catalytic_rank [Fintype X] [Fintype Y]
    (W : Section K X Y A B A B T)
    {M : Matrix A B K} (hM : M ≠ 0) (G : Matrix X Y K)
    (h : ∀ x y, W.act x y M = G x y • M) :
    G.rank ≤ Fintype.card T :=
  Nat.le_of_mul_le_mul_right (W.retained_rank M M G h) (positive_rank hM)

end Section

end QGCT.Quantum.TensorCut
