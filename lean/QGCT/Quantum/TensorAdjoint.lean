module

public import QGCT.Quantum.TensorSection
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Reversing a tensor contraction

A bipartite amplitude matrix has Hilbert–Schmidt pairing tr(Mᴴ N).
Taking the adjoints of all local matrices preserves the crossing
index. Run a pairing-preserving process, select an output eigenspace,
and reverse the process. The resulting contraction returns the original
shared vector times the selected scalar. Its initial Schmidt rank then
cancels even if the parties started with arbitrary entanglement.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace QGCT.Quantum.TensorCut.Section

variable {K X Y A B C D E F T S : Type*} [Field K] [StarRing K]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype T] [Fintype S]
    (U : Section K X Y A B C D T)

def adj : Section K X Y C D A B T where
  left x t := (U.left x t)ᴴ
  right y t := (U.right y t)ᴴ

theorem duality (x : X) (y : Y) (M : Matrix A B K) (N : Matrix C D K) :
    trace ((U.act x y M)ᴴ * N) = trace (Mᴴ * (U.adj.act x y N)) := by
  simp only [act,adj,conjTranspose_sum,conjTranspose_mul,Matrix.sum_mul,
    Matrix.mul_sum,trace_sum]
  apply sum_congr rfl
  intro t _
  rw [Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

def Preserves : Prop :=
  ∀ x y (M N : Matrix A B K), trace ((U.act x y M)ᴴ * U.act x y N) = trace (Mᴴ * N)

theorem Preserves.chain {U : Section K X Y A B C D T} (hU : U.Preserves)
    [Fintype E] [Fintype F] {V : Section K X Y C D E F S} (hV : V.Preserves) :
    (U.thenDo V).Preserves := by
  intro x y M N
  rw [act_then,act_then,hV,hU]

theorem reverse_act (h : U.Preserves) (x : X) (y : Y) (M : Matrix A B K) :
    U.adj.act x y (U.act x y M) = M := by
  apply ext_iff_trace_mul_left.mpr
  intro P
  simpa only [conjTranspose_conjTranspose] using
    (U.duality x y Pᴴ (U.act x y M)).symm.trans (h x y Pᴴ M)

theorem uncompute (h : U.Preserves) (M : Matrix A B K)
    (V : Section K X Y C D C D S) (G : Matrix X Y K)
    (hG : ∀ x y, V.act x y (U.act x y M) = G x y • U.act x y M)
    (x : X) (y : Y) :
    ((U.thenDo V).thenDo U.adj).act x y M = G x y • M := by
  rw [act_then,act_then,hG,act_smul,U.reverse_act h]

theorem observable_rank [Fintype X] [Fintype Y] (h : U.Preserves)
    {M : Matrix A B K} (hM : M ≠ 0)
    (V : Section K X Y C D C D S) (G : Matrix X Y K)
    (hG : ∀ x y, V.act x y (U.act x y M) = G x y • U.act x y M) :
    G.rank ≤ Fintype.card T ^ 2 * Fintype.card S := by
  have hr := catalytic_rank _ hM G (U.uncompute h M V G hG)
  rw [Fintype.card_prod,Fintype.card_prod] at hr
  simpa only [sq,mul_assoc,mul_comm (Fintype.card S)] using hr

end QGCT.Quantum.TensorCut.Section
