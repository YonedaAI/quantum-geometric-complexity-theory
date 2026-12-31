module

public import QGCT.Cycles.LineChain

/-!
# An arbitrary graph with one external coordinate per input bit

The sum-product model allows repeated internal positions, arbitrary
loops, parallel edges and isolated vertices. Local coefficients may
inspect exactly the coordinates and edge labels at their vertex.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

structure Diagram (V E K : Type*) (n : ℕ) where
  root : V
  port : Fin n → V
  src : E → V
  dst : E → V
  dim : E → ℕ
  positive : ∀ e, 0 < dim e
  node : V → Config n → ((e : E) → Fin (dim e)) → K
  locality : ∀ (v : V) (x y : Config n) (u w : (e : E) → Fin (dim e)),
    (∀ i, port i = v → x i = y i) →
    (∀ e, src e = v ∨ dst e = v → u e = w e) → node v x u = node v y w

def combine (k : ℕ) (x : Config k) (y : Config (n-k)) : Config n :=
  fun i => if h : i.val < k then x ⟨i.val,h⟩ else y ⟨i.val-k,by omega⟩

theorem combine_eq (hk : k ≤ n) (x : Config k) (y : Config (n-k)) :
    List.ofFn (combine k x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · simp;omega
  intro i hi hj
  rw [List.getElem_ofFn]
  by_cases h : i < k
  · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn]
    exact dite_eq_left h
  rw [List.getElem_append_right (by simpa using le_of_not_gt h),List.getElem_ofFn]
  simp only [List.length_ofFn,combine,dite_eq_right h]

namespace Diagram

variable {V E : Type*} (G : Diagram V E K n)

def graph : Network V E Unit Unit K where
  left := G.root
  right := G.root
  src := G.src
  dst := G.dst
  dim := G.dim
  positive := G.positive
  node := fun _ _ _ _ => 0

def respects (s : V → Bool) (k : ℕ) := ∀ i, s (G.port i) = true ↔ i.val < k

def placed (p : V → ℝ) := ∀ i, p (G.port i) = (i.val:ℝ)+1

variable (s : V → Bool) [Fintype V]

def leftTerm (x : Config k) (u : G.graph.Boundary s) (l : G.graph.LeftInside s) :=
  ∏ v : {v // s v = true}, G.node v.val (combine (n := n) k x (fun _ => false))
    ((G.graph.split s).symm (u,l,fun e => ⟨0,G.positive e.val.val⟩))

def rightTerm (k : ℕ) (y : Config (n-k)) (u : G.graph.Boundary s)
    (r : G.graph.RightInside s) :=
  ∏ v : {v // s v ≠ true}, G.node v.val (combine (n := n) k (fun _ => false) y)
    ((G.graph.split s).symm (u,fun e => ⟨0,G.positive e.val.val⟩,r))

theorem separate (hs : G.respects s k) (x : Config k) (y : Config (n-k))
    (u : G.graph.Boundary s) (l : G.graph.LeftInside s) (r : G.graph.RightInside s) :
    (∏ v, G.node v (combine k x y) ((G.graph.split s).symm (u,l,r))) =
      G.leftTerm s x u l * G.rightTerm s k y u r := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => s v = true)]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl (fun v _ => G.locality _ _ _ _ _ (fun i hi => ?_) (fun e he => ?_))
    · have h : i.val < k := (hs i).mp (by rw [hi];exact v.property)
      simp only [combine,dite_eq_left h]
    exact G.graph.left_agree s u l r _ v.val v.property e he
  refine prod_congr rfl (fun v _ => G.locality _ _ _ _ _ (fun i hi => ?_) (fun e he => ?_))
  · have h : ¬ i.val < k := fun ht => v.property (by rw [← hi];exact (hs i).mpr ht)
    simp only [combine,dite_eq_right h]
  exact G.graph.right_agree s u l _ r v.val v.property e he

variable [Fintype E] [DecidableEq E]

def contract (x : Config n) : K := ∑ u : G.graph.Assignment, ∏ v, G.node v x u

def realizes (F : List Bool → K) := ∀ x, G.contract x = F (List.ofFn x)

theorem factor (h : G.realizes F) (hk : k ≤ n) (hs : G.respects s k) :
    ∃ (L : Matrix (Config k) (G.graph.Boundary s) K)
      (R : Matrix (G.graph.Boundary s) (Config (n-k)) K), slice F k (n-k) = L * R := by
  let L := Matrix.of fun x u => ∑ l, G.leftTerm (k := k) s x u l
  let R := Matrix.of fun u y => ∑ r, G.rightTerm s k y u r
  refine ⟨L,R,?_⟩
  ext x y
  rw [slice,Matrix.of_apply,← combine_eq hk,← h,contract,Matrix.mul_apply]
  rw [← (G.graph.split s).symm.sum_comp (fun u => ∏ v, G.node v (combine k x y) u)]
  simp only [Fintype.sum_prod_type,G.separate s hs,L,R,Matrix.of_apply,sum_mul_sum]

theorem cut (h : G.realizes F) (hk : k ≤ n) (hs : G.respects s k) :
    (slice F k (n-k)).rank ≤ ∏ e with G.graph.Cross s e, G.dim e := by
  obtain ⟨L,R,hr⟩ := G.factor s h hk hs
  rw [hr]
  exact (rank_le_shared_index L R).trans_eq (G.graph.card_boundary s)

end Diagram


end Line

end QGCT.Cycles
