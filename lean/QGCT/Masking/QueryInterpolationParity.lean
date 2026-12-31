module

public import QGCT.Masking.QueryInterpolationCost
public import QGCT.Masking.QuerySparseCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis

/-!
# Batching the parity coordinates

Group input coordinates by their pattern across the desired parity
outputs. Compute one parity for each group, then reuse each group at
all the relevant outputs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity Cslib.Circuits Cslib.Circuits.Boolean QGCT.Voting
open scoped Classical

namespace Coherent.Interpolation

open Amplifier

variable {n k d : ℕ} {I : Type*}

def parity (S : Finset I) (u : I → BooleanFunction n) : BooleanFunction n :=
  fun x => decide (∏ i ∈ S, zs (u i x) = -1)

theorem parity_sign (S : Finset I) (u : I → BooleanFunction n) (x : BitString n) :
    zs (parity S u x) = ∏ i ∈ S, zs (u i x) := by
  have hh : (∏ i ∈ S, zs (u i x))^2 = 1 := by rw [← prod_pow]; simp
  rcases sq_eq_one_iff.mp hh with h|h <;> simp [parity,h]

theorem parity_cost (S : Finset I) (u : I → BooleanFunction n)
    {R : Set (BooleanFunction n)} (h : ∀ i, u i ∈ R) :
    Synthesis interpretation R {parity S u} (#S*4+1) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : parity ∅ u = fun _ => false := by funext x; simp [parity]
    rw [he,card_empty,zero_mul,zero_add]
    exact Synthesis.const _
  | @insert i S hi ih =>
    have he : parity (insert i S) u = fun x => u i x ^^ parity S u x := by
      funext x
      apply zs_injective
      rw [zs_xor,parity_sign,parity_sign,prod_insert hi]
    rw [he,card_insert_of_notMem hi]
    exact ((Synthesis.of_mem (h i)).xor ih).mono .rfl .rfl (by omega)

def group (P : Fin n → BitString d) (y : BitString d) :=
  parity (univ.filter fun i => P i = y) (fun i x => x i)

theorem groups_cost (P : Fin n → BitString d) :
    Synthesis interpretation (inputs n) (Set.range (group P)) (4*n+2^d) := by
  let G y := univ.filter fun i => P i = y
  have ht : ∑ y, #(G y) = n := by
    simpa [G] using sum_card_fiberwise_eq_card_filter univ univ P
  have he (y : BitString d) : Synthesis interpretation (inputs n) {group P y} (#(G y)*4+1) :=
    parity_cost (G y) (fun i x => x i) (fun i => ⟨i,rfl⟩)
  apply (Synthesis.family _ _ he).mono .rfl .rfl
  rw [sum_add_distrib,← sum_mul,ht]
  simp [BitString,mul_comm]

theorem regroup (W : Fin d → BitString n) (j : Fin d) :
    character (W j) =
      parity (univ.filter (fun y : BitString d => y j)) (group (fun i a => W a i)) := by
  funext x
  apply zs_injective
  rw [character_zs,parity_sign,chi]
  let P : Fin n → BitString d := fun i a => W a i
  have he (y : BitString d) :
      (∏ i : Fin n with P i = y, zs (W j i && x i)) =
        if y j then zs (group P y x) else 1 := by
    have hh := prod_congr (s₁ := univ.filter fun i => P i = y) rfl
      (f := fun i => zs (W j i && x i)) (g := fun i => zs (y j && x i))
      (fun i hi => by rw [← congrFun (mem_filter.mp hi).2 j])
    rw [hh]
    cases hy : y j <;> simp [group,parity_sign]
  rw [← prod_fiberwise univ P (fun i => zs (W j i && x i))]
  simp only [he,← prod_filter]
  rfl

theorem batch (W : Fin d → BitString n) :
    Synthesis interpretation (inputs n) (coordinates (project W))
      (4*n+2^d+d*(2^d*4+1)) := by
  let P : Fin n → BitString d := fun i a => W a i
  apply (groups_cost P).trans
  have he (j : Fin d) : Synthesis interpretation (inputs n ∪ Set.range (group P))
      {character (W j)} (2^d*4+1) := by
    rw [regroup]
    refine (parity_cost _ _ (fun y => Or.inr ⟨y,rfl⟩)).mono .rfl .rfl ?_
    have hh := card_filter_le univ (fun y : BitString d => y j)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa [BitString] using hh)) _
  unfold coordinates project
  simpa using Synthesis.family (fun j => character (W j)) (fun _ => 2^d*4+1) he

theorem batch_linear (hn : 16 ≤ n) (W : Fin (Sparse.width n) → BitString n) :
    Synthesis interpretation (inputs n) (coordinates (project W)) (9*n) := by
  obtain ⟨h₁,h₂,h₃⟩ := Sparse.width_bounds hn
  apply (batch W).mono .rfl .rfl
  linarith only [h₂,(Nat.mul_le_mul_right (2^Sparse.width n) h₁).trans h₃,
    Nat.zero_le (2^Sparse.width n)]

theorem packed (W : Fin k → BitString n) {r : ℕ} (hn : 16 ≤ n)
    (hk : k ≤ r * Sparse.width n) : poolCost (coordinates (project W)) ≤ r*(9*n) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Fin r × Fin (Sparse.width n)) by simpa)
  let Z := Function.extend e W (fun _ => origin n)
  let R i := coordinates (project (fun j => Z (i,j)))
  have hs : Synthesis interpretation (inputs n) (⋃ i, R i) (r*(9*n)) := by
    simpa using Synthesis.iUnion R (fun _ => 9*n)
      (fun i => batch_linear hn (fun j => Z (i,j)))
  have hi : coordinates (project W) ⊆ ⋃ i, R i := by
    rintro _ ⟨j,rfl⟩
    refine Set.mem_iUnion.mpr ⟨(e j).1,(e j).2,?_⟩
    exact congrArg character (e.injective.extend_apply W (fun _ => origin n) j)
  obtain ⟨_,p,hp,_,hc⟩ := hs 0 .empty (inputs_subset_available _)
  exact (poolCost_le p (hi.trans hc)).trans (by simpa using hp)

end Coherent.Interpolation

end QGCT.Masking
