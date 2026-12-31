module

public import QGCT.Quantum.TokenBandwidth
public import QGCT.BooleanSemantics.MatrixRank
import Mathlib.Order.Extension.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Field-independent rank on both truth values

Any matrix supported exactly on the rejecting entries has full rank
on a square submatrix of size 2^k. Order the subsets by an extension
of inclusion and use complemented subsets as columns. The ordinary
acceptance matrix loses at most one rank under complementation.
-/

@[expose] public section

noncomputable section

open Finset Cslib QGCT.BooleanSemantics
open Cslib.BitString (bitVal)

namespace QGCT.Quantum.Token

variable {m k : ℕ} {D : Finset (Fin (m*m))} {K : Type*} [Field K]

theorem EmbedsIntersection.support_rank (h : EmbedsIntersection D k)
    (M : Matrix (BitString (m*m)) (BitString (m*m)) K)
    (hs : ∀ x y, M x y = 0 ↔ directedHamiltonian m (mix D x y) = true) :
    2^k ≤ M.rank := by
  obtain ⟨x,hx⟩ := h
  let α := Finset (Fin k)
  let e : LinearExtension α ≃ α := Equiv.refl _
  let _ : Fintype (LinearExtension α) := Fintype.ofEquiv α e.symm
  let r := fun i => x (e i)
  let c := fun i => x (e i)ᶜ
  let N := M.submatrix r c
  have hzero (i j) : N i j = 0 ↔ ¬Disjoint (e i) (e j)ᶜ := by
    change M (x (e i)) (x (e j)ᶜ) = 0 ↔ _
    rw [hs,hx]
  have htri : N.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    apply (hzero i j).mpr
    intro hdis
    have he : e i ≤ e j := fun a ha => by_contra fun hn =>
      disjoint_left.mp hdis ha (mem_compl.mpr hn)
    exact (not_le_of_gt hji) ((toLinearExtension (α := α)).monotone he)
  have hd (i) : N.diag i ≠ 0 := fun hz => (hzero i i).mp hz disjoint_compl_right
  have hr : N.rank = Fintype.card (LinearExtension α) :=
    Matrix.rank_of_det_ne_zero (htri.det_ne_zero_iff.mpr hd)
  have hsub := M.rank_submatrix_le_of_finite_width r c
  rw [hr,Fintype.card_congr e] at hsub
  simpa [α] using hsub

theorem EmbedsIntersection.reject_rank (h : EmbedsIntersection D k) (K : Type*) [Field K] :
    2^k ≤ (cutMatrix K D (fun x => !directedHamiltonian m x)).rank := by
  apply h.support_rank
  intro x y
  rw [cutMatrix_apply]
  cases directedHamiltonian m (mix D x y) <;> simp

theorem complement_rank {n : ℕ} (K : Type*) [Field K] (S : Finset (Fin n))
    (f : BooleanFunction n) :
    (cutMatrix K S (fun x => !f x)).rank ≤ (cutMatrix K S f).rank + 1 := by
  classical
  let M := cutMatrix K S f
  let N := cutMatrix K S (fun x => !f x)
  let u : BitString n → K := fun _ => 1
  let A := Submodule.span K (Set.range M.row)
  let B := Submodule.span K ({u} : Set (BitString n → K))
  have hs : Submodule.span K (Set.range N.row) ≤ A ⊔ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have he : N.row x = u - M.row x := by
      funext y
      change bitVal K (!f (mix S x y)) = 1 - bitVal K (f (mix S x y))
      cases f (mix S x y) <;> simp
    rw [he]
    exact Submodule.sub_mem _ ((show B ≤ A ⊔ B from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))) ((show A ≤ A ⊔ B from le_sup_left)
      (Submodule.subset_span (Set.mem_range_self _)))
  have hb : Module.finrank K B ≤ 1 := by
    apply (finrank_span_le_card (R := K) ({u} : Set (BitString n → K))).trans
    simp
  rw [← Matrix.finrank_span_range_row,← Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono hs).trans ((Submodule.finrank_add_le_finrank_add_finrank A B).trans
    (Nat.add_le_add_left hb _))

theorem EmbedsIntersection.accept_rank (h : EmbedsIntersection D k) (K : Type*) [Field K] :
    2^k ≤ (cutMatrix K D (directedHamiltonian m)).rank + 1 :=
  (h.reject_rank K).trans (complement_rank _ _ _)

theorem balanced_rank (K : Type*) [Field K] (hD : Balanced D) (hm : 32 ≤ m) :
    ∃ k, m*m ≤ 64*k ∧
      2^k ≤ (cutMatrix K D (directedHamiltonian m)).rank + 1 ∧
      2^k ≤ (cutMatrix K D (fun x => !directedHamiltonian m x)).rank := by
  obtain ⟨k,hk,h⟩ := balanced hD hm
  exact ⟨k,hk,h.accept_rank K,h.reject_rank K⟩

end QGCT.Quantum.Token
