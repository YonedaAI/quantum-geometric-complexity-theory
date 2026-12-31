module

public import QGCT.TensorPricing.Bond
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Prod

/-!
# Two open legs of a finite tensor network

Edges are indexed separately from their endpoints, so parallel edges and
loops are allowed. Each internal label ranges over a positive finite
dimension. Vertex coefficients can inspect only the incident labels and
the external coordinates attached to that vertex. The two marked vertices
need not be distinct.

A cut partitions an assignment into three independent pieces, the crossing
labels and the two sets of internal labels. Locality will turn this
bijection into a factorization of the contracted matrix.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

/-- A finite graph with local tensors and one open coordinate at each
of two marked vertices. The endpoint order of an edge is bookkeeping. -/
structure Network (V E X Y K : Type*) where
  left : V
  right : V
  src : E → V
  dst : E → V
  dim : E → ℕ
  positive : ∀ e, 0 < dim e
  node : ∀ v : V, (v = left → X) → (v = right → Y) →
    ((e : E) → (src e = v ∨ dst e = v) → Fin (dim e)) → K

namespace Network

variable {V E X Y K : Type*} (G : Network V E X Y K)

/-- Complete choice of the internal indices. -/
abbrev Assignment := (e : E) → Fin (G.dim e)

/-- Vertex coefficient evaluated on a global assignment. -/
def value (x : X) (y : Y) (σ : G.Assignment) (v : V) : K :=
  G.node v (fun _ => x) (fun _ => y) (fun e _ => σ e)

/-- Ordinary sum-product tensor contraction. -/
def contract [CommSemiring K] [Fintype V] [Fintype E] [DecidableEq E] : Matrix X Y K :=
  Matrix.of fun x y => ∑ σ : G.Assignment, ∏ v, G.value x y σ v

variable (s : V → Bool)

/-- A crossing edge is counted once, in either orientation. -/
abbrev Cross (e : E) : Prop := s (G.src e) ≠ s (G.dst e)

abbrev Boundary := (e : {e // G.Cross s e}) → Fin (G.dim e.val)

abbrev Internal := {e // ¬ G.Cross s e}

abbrev LeftInside :=
  (e : {e : G.Internal s // s (G.src e.val) = true}) → Fin (G.dim e.val.val)

abbrev RightInside :=
  (e : {e : G.Internal s // s (G.src e.val) ≠ true}) → Fin (G.dim e.val.val)

/-- Partition all edges, first by crossing and then by which side
contains a noncrossing edge. -/
def split : G.Assignment ≃ G.Boundary s × G.LeftInside s × G.RightInside s :=
  (Equiv.piEquivPiSubtypeProd (G.Cross s) (fun e => Fin (G.dim e))).trans
    ((Equiv.refl _).prodCongr
      (Equiv.piEquivPiSubtypeProd (fun e : G.Internal s => s (G.src e.val) = true)
        (fun e => Fin (G.dim e.val))))

/-- On the left, a vertex can read no right-internal label. -/
theorem left_agree (u : G.Boundary s) (l : G.LeftInside s) (r r' : G.RightInside s)
    (v : V) (hv : s v = true) (e : E) (he : G.src e = v ∨ G.dst e = v) :
    (G.split s).symm (u,l,r) e = (G.split s).symm (u,l,r') e := by
  have h₁ := (G.split s).apply_symm_apply (u,l,r)
  have h₂ := (G.split s).apply_symm_apply (u,l,r')
  by_cases hc : G.Cross s e
  · exact congrFun ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm) ⟨e,hc⟩
  · have hs : s (G.src e) = true := by
      rcases he with h | h
      · exact h ▸ hv
      · rw [not_ne_iff.mp hc, h, hv]
    exact congrFun ((congrArg (fun z => z.2.1) h₁).trans
      (congrArg (fun z => z.2.1) h₂).symm) ⟨⟨e,hc⟩,hs⟩

/-- On the right, a vertex can read no left-internal label. -/
theorem right_agree (u : G.Boundary s) (l l' : G.LeftInside s) (r : G.RightInside s)
    (v : V) (hv : s v ≠ true) (e : E) (he : G.src e = v ∨ G.dst e = v) :
    (G.split s).symm (u,l,r) e = (G.split s).symm (u,l',r) e := by
  have h₁ := (G.split s).apply_symm_apply (u,l,r)
  have h₂ := (G.split s).apply_symm_apply (u,l',r)
  by_cases hc : G.Cross s e
  · exact congrFun ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm) ⟨e,hc⟩
  · have hs : s (G.src e) ≠ true := by
      rcases he with h | h
      · exact h ▸ hv
      · rwa [not_ne_iff.mp hc, h]
    exact congrFun ((congrArg (fun z => z.2.2) h₁).trans
      (congrArg (fun z => z.2.2) h₂).symm) ⟨⟨e,hc⟩,hs⟩

variable [Fintype V] [CommSemiring K]

/-- The dummy values used to complete an assignment are never read by
vertices on the other side of the cut. -/
def leftWeight (hr : s G.right ≠ true) (x : X) (u : G.Boundary s) (l : G.LeftInside s) : K :=
  ∏ v : {v // s v = true}, G.node v.val (fun _ => x)
    (fun h => False.elim (hr (h ▸ v.property)))
    (fun e _ => (G.split s).symm (u,l,fun i => ⟨0, G.positive i.val.val⟩) e)

def rightWeight (hl : s G.left = true) (y : Y) (u : G.Boundary s) (r : G.RightInside s) : K :=
  ∏ v : {v // s v ≠ true}, G.node v.val
    (fun h => False.elim (v.property (h.symm ▸ hl))) (fun _ => y)
    (fun e _ => (G.split s).symm (u,fun i => ⟨0, G.positive i.val.val⟩,r) e)

/-- At fixed crossing labels the vertex product separates into local factors. -/
theorem prod_value_split (hl : s G.left = true) (hr : s G.right ≠ true)
    (x : X) (y : Y) (u : G.Boundary s) (l : G.LeftInside s) (r : G.RightInside s) :
    (∏ v, G.value x y ((G.split s).symm (u,l,r)) v) =
      G.leftWeight s hr x u l * G.rightWeight s hl y u r := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => s v = true)]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun v _ => ?_
    unfold value
    apply congrArg₂ (G.node v.val (fun _ => x))
    · funext hv
      exact False.elim (hr (hv ▸ v.property))
    · funext e he
      exact G.left_agree s u l r _ v.val v.property e he
  · refine prod_congr rfl fun v _ => ?_
    unfold value
    refine congrArg₂ (fun a b => G.node v.val a (fun _ => y) b) ?_ ?_
    · funext hv
      exact False.elim (v.property (hv.symm ▸ hl))
    · funext e he
      exact G.right_agree s u l _ r v.val v.property e he

variable [Fintype E] [DecidableEq E]

/-- Every separating cut yields a matrix product indexed by the actual
assignments of its crossing edges. No acyclicity assumption is needed. -/
theorem cut_factorization (hl : s G.left = true) (hr : s G.right ≠ true) :
    ∃ (L : Matrix X (G.Boundary s) K) (R : Matrix (G.Boundary s) Y K),
      G.contract = L * R := by
  let L : Matrix X (G.Boundary s) K := Matrix.of fun x u => ∑ l, G.leftWeight s hr x u l
  let R : Matrix (G.Boundary s) Y K := Matrix.of fun u y => ∑ r, G.rightWeight s hl y u r
  refine ⟨L, R, ?_⟩
  ext x y
  simp only [contract, Matrix.of_apply, Matrix.mul_apply, L, R, sum_mul_sum]
  rw [← (G.split s).symm.sum_comp (fun σ => ∏ v, G.value x y σ v)]
  simp only [Fintype.sum_prod_type, G.prod_value_split s hl hr x y]

omit [Fintype V] [CommSemiring K] in
/-- Dimension of the cut interface, including the empty product one. -/
theorem card_boundary :
    Fintype.card (G.Boundary s) = ∏ e with G.Cross s e, G.dim e := by
  rw [prod_subtype _ (p := G.Cross s) (F := inferInstance) (by simp) G.dim]
  simp [Boundary, Fintype.card_pi]


end Network

namespace Network

variable {V E X Y K : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Field K]
    [Finite Y] (G : Network V E X Y K) (s : V → Bool)

/-- Each separating cut has dimension at least the output matrix rank. -/
theorem rank_le_cut (hl : s G.left = true) (hr : s G.right ≠ true) :
    G.contract.rank ≤ ∏ e with G.Cross s e, G.dim e := by
  obtain ⟨L,R,he⟩ := G.cut_factorization s hl hr
  rw [he, ← G.card_boundary s]
  exact rank_le_shared_index L R

/-- Additive version in bits, with the project's zero-rank convention. -/
theorem bits_rank_le_cut (hl : s G.left = true) (hr : s G.right ≠ true) :
    bits G.contract.rank ≤ ∑ e with G.Cross s e, bits (G.dim e) := by
  rw [← bits_prod _ G.dim (fun e _ => G.positive e)]
  by_cases hz : G.contract.rank = 0
  · rw [hz, show bits 0 = 0 by simp [bits]]
    exact bits_nonneg _
  exact bits_mono (Nat.pos_of_ne_zero hz) (G.rank_le_cut s hl hr)

end Network
end QGCT.TensorPricing
