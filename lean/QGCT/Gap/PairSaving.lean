module

public import QGCT.Gap.PairAdjoin

/-!
# Linear batch savings for a single disjunction

The ordinary positive construction uses eleven gates per
block, less one gate at the output. The two-copy batch
saves one gate per block. The same saving repeats for
each pair in every larger batch.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {c : I × Vertex ↪ Fin n}

def block (c : I × Vertex ↪ Fin n) (i : I) : Wire n :=
  fun x => seven (fun v => x (c (i,v)))

def gather (c : I × Vertex ↪ Fin n) (S : Finset I) : Wire n :=
  fun x => decide (∃ i ∈ S, block c i x = true)

theorem singleton (c : I × Vertex ↪ Fin n) (i : I) :
    gather c {i} = block c i := by funext x; simp [gather]

theorem insert_block [DecidableEq I] (c : I × Vertex ↪ Fin n) (i : I) (S : Finset I) :
    gather c (insert i S) = joinBit (block c i) (gather c S) := by
  funext x
  simp [gather,joinBit]

theorem gather_all [Fintype I] (c : I × Vertex ↪ Fin n) :
    gather c univ = combined c := by
  funext x
  simp [gather,block,combined]

theorem block_batch (c : I × Vertex ↪ Fin n) (i : I) (N : ℕ) :
    batchCost {block c i} N + N/2 ≤ N*10 := by
  let x (v : Vertex) := source (c (i,v))
  have hx (v) : x v ∈ inputs n := ⟨_,rfl⟩
  have hs : Build (triangle (x 6) (x 0) (x 1) (x 2)) {block c i} 5 :=
    selector_build (hx 3) (hx 4) (hx 5) _ _ _
  have hu : poolCost {block c i} ≤ 10 :=
    ((triangle_build (hx 6) (hx 0) (hx 1) (hx 2)).thenBuild hs).bound
  have hv : batchCost {block c i} 2 ≤ 19 :=
    finish_pair (triangle_pair (hx 6) (hx 0) (hx 1) (hx 2)) hs
  have h := (produces_iff.mp (batchCost_spec {block c i} 2)).smul (N/2)
  rw [smul_smul,smul_smul] at h
  have e := batchCost_le (produces_iff.mpr h)
  have ht := batchCost_subadd {block c i} (N/2*2) (N%2)
  rw [Nat.div_add_mod' N 2] at ht
  have hh := (batchCost_upper {block c i} (N%2)).trans (Nat.mul_le_mul_left _ hu)
  have hw := Nat.mul_le_mul_left (N/2) hv
  omega

theorem gather_batch (c : I × Vertex ↪ Fin n) (S : Finset I) (h : S.Nonempty) (N : ℕ) :
    batchCost {gather c S} N + S.card*(N/2) + N ≤ S.card*(N*11) := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert i S hi ih =>
    have hb := block_batch c i N
    by_cases hn : S.Nonempty
    · have hu := ih hn
      rw [insert_block,card_insert_of_notMem hi,add_mul,add_mul]
      have hh := batch_join (block c i) (gather c S) N
      omega
    rw [not_nonempty_iff_eq_empty.mp hn,insert_empty_eq,singleton,card_singleton]
    omega

theorem target_batch (hm : 0 < m) (N : ℕ) :
    batchCost {target m} N + m*(N/2) ≤ N*(11*m-1) := by
  have he := gather_batch (layout m) univ (by simpa [← card_pos] using hm) N
  rw [card_univ,Fintype.card_fin,gather_all,mul_comm m (N*11),mul_assoc] at he
  rw [Nat.mul_sub,mul_one]
  exact Nat.le_sub_of_add_le he

theorem target_upper (hm : 0 < m) :
    complexity interpretation (Cslib.Circuits.single (target m)) ≤ 11*m-1 := by
  simpa only [singleton_cost_one,show 1 / 2 = (0:ℕ) by decide,mul_zero,add_zero,one_mul] using
    target_batch hm 1

theorem target_price (hm : 0 < m) : maximumPrice {target m} ≤ (21*(m:ℝ)-2)/2 := by
  have hb : batchCost {target m} 2 + m + 2 ≤ 22*m := by
    have h := target_batch hm 2
    omega
  have hr : (batchCost {target m} 2:ℝ) + m + 2 ≤ 22*m := by exact_mod_cast hb
  linarith only [hr,two_pool_price {target m}]

end QGCT.Gap.PairTests
