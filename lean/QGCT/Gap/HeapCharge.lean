module

public import QGCT.Gap.InversionBatch

/-!
# Sharp concave charges at arbitrary descent counts

Number the binary tree from zero. The first B−1 nodes are internal,
and each of the next B nodes is a leaf. Assign each internal node the
number of leaves below it, continuing the sequence by ones beyond the
tree. These nonincreasing integer weights give a concave charge of
budget B. After k<B covered edges, the next k+1 weights sum to B.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {B i k j m h : ℕ}

def leafWeight (B i : ℕ) : ℕ :=
  if i+1 < B then leafWeight B (2*i+1) + leafWeight B (2*i+2) else 1
termination_by B-i
decreasing_by all_goals omega

theorem leaf_unit (hu : B ≤ i+1) : leafWeight B i = 1 := by
  rw [leafWeight,ite_eq_right (not_lt.mpr hu)]

theorem leaf_branch (hu : i+1 < B) :
    leafWeight B i = leafWeight B (2*i+1) + leafWeight B (2*i+2) := by
  rw [leafWeight,ite_eq_left hu]

theorem leaf_pos (B i : ℕ) : 0 < leafWeight B i := by
  by_cases hu : i+1 < B
  · rw [leaf_branch hu]
    exact (leaf_pos B (2*i+1)).trans_le (Nat.le_add_right _ _)
  rw [leaf_unit (by omega)]
  decide
termination_by B-i
decreasing_by omega

theorem leaf_decay (B i : ℕ) : leafWeight B (i+1) ≤ leafWeight B i := by
  by_cases hu : i+1+1 < B
  · rw [leaf_branch hu,leaf_branch (show i+1 < B by omega)]
    have h₁ := leaf_decay B (2*i+1)
    have h₂ := leaf_decay B (2*i+2)
    have h₃ := leaf_decay B (2*i+3)
    rw [show 2*(i+1)+1 = 2*i+3 by omega,show 2*(i+1)+2 = 2*i+4 by omega]
    exact Nat.add_le_add (h₂.trans h₁) (h₃.trans h₂)
  rw [leaf_unit (by omega)]
  exact leaf_pos B i
termination_by B-i
decreasing_by all_goals omega

theorem leaf_anti (B : ℕ) : Antitone (leafWeight B) :=
  antitone_nat_of_succ_le (leaf_decay B)

def treeCharge (B k : ℕ) := ∑ i ∈ range k, leafWeight B i

@[simp] theorem tree_zero (B : ℕ) : treeCharge B 0 = 0 := by simp [treeCharge]

theorem tree_succ (B k : ℕ) : treeCharge B (k+1) = treeCharge B k + leafWeight B k :=
  sum_range_succ _ _

theorem tree_strict (B : ℕ) : StrictMono (treeCharge B) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [tree_succ]
  exact Nat.lt_add_of_pos_right (leaf_pos _ _)

theorem tree_square {u i a c : ℕ} (B : ℕ) (hi : i ≤ a) (h : a ≤ u) (hc : u+i ≤ a+c) :
    treeCharge B u + treeCharge B i ≤ treeCharge B a + treeCharge B c := by
  let t := u - a
  have hu : u = a+t := by unfold t; omega
  have hv : i+t ≤ c := by unfold t; omega
  have hh : ∑ j ∈ range t, leafWeight B (a+j) ≤ ∑ j ∈ range t, leafWeight B (i+j) :=
    sum_le_sum fun j _ => leaf_anti B (Nat.add_le_add_right hi _)
  rw [hu]
  apply le_trans _ (Nat.add_le_add_left ((tree_strict B).monotone hv) _)
  unfold treeCharge
  rw [sum_range_add,sum_range_add]
  omega

theorem tree_tail (hu : B ≤ k+1) (j : ℕ) :
    treeCharge B (k+j) = treeCharge B k + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,tree_succ,ih,leaf_unit (by omega),Nat.add_assoc]

theorem tree_expand (hk : k < B) :
    treeCharge B (2*k+1) = treeCharge B k + leafWeight B 0 := by
  induction k with
  | zero => simp [tree_succ]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,tree_succ,tree_succ,
      ih (by omega),tree_succ]
    have hh := leaf_branch hk
    omega

theorem leaf_root (hb : 0 < B) : leafWeight B 0 = B := by
  have he := tree_expand (show B-1 < B by omega)
  rw [show 2*(B-1)+1 = B-1+B by omega,tree_tail (by omega)] at he
  exact (Nat.add_left_cancel he).symm

theorem tree_step (hj : j ≤ 2*k+1) (B : ℕ) :
    min (treeCharge B j) (treeCharge B (2*B)) ≤
      min (treeCharge B k) (treeCharge B (2*B)) + B := by
  by_cases hk : k < B
  · have hh := (tree_strict B).monotone hj
    rw [tree_expand hk,leaf_root (by omega)] at hh
    omega
  have ht := (tree_strict B).monotone (le_of_not_gt hk)
  have hu : treeCharge B (2*B) = treeCharge B B + B := by
    rw [two_mul,tree_tail (by omega)]
  omega

theorem tree_dyadic (hb : 0 < B) (hk : 2^m ≤ 2*B) :
    treeCharge B (2^m-1) = m*B := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := Nat.two_pow_pos m
    rw [pow_succ] at hk ⊢
    have hl : 2^m-1 < B := by omega
    rw [show 2^m*2-1 = 2*(2^m-1)+1 by omega,tree_expand hl,leaf_root hb,
      ih (by omega),Nat.succ_mul]

theorem tree_endpoint (hb : 0 < B) (h₁ : B ≤ 2^m) (h₂ : 2^m ≤ 2*B) (hh : 2^m ≤ h+1) :
    treeCharge B h = m*B + (h+1-2^m) := by
  have hp := Nat.two_pow_pos m
  have ht := tree_tail (B := B) (k := 2^m-1) (by omega) (h+1-2^m)
  rw [show 2^m-1+(h+1-2^m) = h by omega,tree_dyadic hb h₂] at ht
  exact ht

end QGCT.Gap.Slices
