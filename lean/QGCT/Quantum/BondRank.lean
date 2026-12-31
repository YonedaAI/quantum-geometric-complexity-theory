module

public import QGCT.Quantum.BondLabels
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The cut bound for arbitrary finite tensor contractions

Each tensor may read all incident labels, and each label may be shared
by any number of tensors. A cut charges a label just once when both
sides read it. Tensor values may cancel, and neither the topology of
the incidence hypergraph nor an order of contraction is prescribed.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace QGCT.Quantum.TensorCut

structure Network (K X V E : Type*) (D : E → Type*) where
  pins : V → Finset E
  tensor : V → X → ((i : E) → D i) → K
  congr : ∀ v x a b, (∀ i ∈ pins v, a i = b i) → tensor v x a = tensor v x b

namespace Network

variable {K X V E : Type*} {D : E → Type*} [Field K] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)]
    (N : Network K X V E D) (W : Finset V)

def value (x : X) : K := ∑ a, ∏ v, N.tensor v x a

def bonds := W.biUnion N.pins

def crossing := N.bonds W ∩ N.bonds Wᶜ

def dimension := ∏ i ∈ N.crossing W, Fintype.card (D i)

def capacity (q : E → ℕ) := ∑ i ∈ N.crossing W, q i

def Respects (g : X → X → X) : Prop :=
  ∀ v x y a, N.tensor v (g x y) a = N.tensor v (if v ∈ W then x else y) a

section Factor

variable {g : X → X → X} (hg : N.Respects W g) (x y : X)
    (t : Labels D (N.bonds W ∩ N.bonds Wᶜ))
    (a a' : Labels D (N.bonds W \ N.bonds Wᶜ)) (b b' : Labels D (N.bonds W)ᶜ)

include hg

omit [∀ e, Fintype (D e)] in
private lemma separate :
    (∏ v, N.tensor v (g x y) (unpack D (N.bonds W) (N.bonds Wᶜ) t a b)) =
    (∏ v ∈ W, N.tensor v x (unpack D (N.bonds W) (N.bonds Wᶜ) t a b')) *
    (∏ v ∈ Wᶜ, N.tensor v y (unpack D (N.bonds W) (N.bonds Wᶜ) t a' b)) := by
  rw [← prod_mul_prod_compl W]
  congr 1
  · apply prod_congr rfl
    intro v hv
    rw [hg,ite_eq_left hv]
    exact N.congr _ _ _ _ fun i hi =>
      unpack_left _ _ _ _ _ _ _ (mem_biUnion.mpr ⟨v,hv,hi⟩)
  apply prod_congr rfl
  intro v hv
  rw [hg,ite_eq_right (mem_compl.mp hv)]
  exact N.congr _ _ _ _ fun i hi =>
    unpack_right _ _ _ _ _ _ _ (mem_biUnion.mpr ⟨v,hv,hi⟩)

theorem factor (z : (i : E) → D i) :
    ∃ (P : Matrix X (Labels D (N.crossing W)) K) (Q : Matrix (Labels D (N.crossing W)) X K),
      Matrix.of (fun x y => N.value (g x y)) = P * Q := by
  let L := N.bonds W
  let R := N.bonds Wᶜ
  let a₀ : Labels D (L \ R) := fun i => z i
  let b₀ : Labels D Lᶜ := fun i => z i
  refine ⟨Matrix.of fun x t => ∑ a, ∏ v ∈ W, N.tensor v x (unpack D L R t a b₀),
    Matrix.of fun t y => ∑ b, ∏ v ∈ Wᶜ, N.tensor v y (unpack D L R t a₀ b),?_⟩
  ext x y
  rw [Matrix.of_apply,value,← (labelSplit D L R).symm.sum_comp,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Matrix.of_apply,sum_mul_sum]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  exact N.separate W hg x y t a a₀ b b₀

end Factor

theorem rank_le [Fintype X] {g : X → X → X} (hg : N.Respects W g) :
    (Matrix.of (fun x y => N.value (g x y))).rank ≤ N.dimension W := by
  rcases isEmpty_or_nonempty ((i : E) → D i) with hi | h
  · have he : Matrix.of (fun x y => N.value (g x y)) = 0 := by ext; simp [value]
    simp [he]
  obtain ⟨z⟩ := h
  obtain ⟨P,Q,he⟩ := N.factor W hg z
  rw [he]
  simpa only [labels_card,dimension] using (rank_mul_le_left P Q).trans (rank_le_card_width _)

omit [Field K] [Fintype E] in
theorem dimension_le (q : E → ℕ) (hq : ∀ i, Fintype.card (D i) ≤ 2^q i) :
    N.dimension W ≤ 2^(N.capacity W q) := by
  unfold dimension capacity
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun i _ => hq i)

end Network

end QGCT.Quantum.TensorCut
