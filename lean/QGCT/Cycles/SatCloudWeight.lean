module

public import QGCT.Cycles.SatCloudConstraint

/-!
# Length budget for the surviving clauses

Short addresses are charged at most once per clause. All other
addresses pay for the framing overhead out of their bit lengths.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

def weight (C : Clause ℕ) := 8*((C.map Prod.fst).map Nat.size).sum

theorem total_weight (φ : CNF ℕ) :
    (φ.map weight).sum = 8*(φ.vars.map Nat.size).sum := by
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [weight,CNF.vars,List.flatten_cons,List.map_append,List.sum_append,
      mul_add]

theorem weight_le (x : Word) : ((formula x).map weight).sum ≤ x.length := by
  rw [total_weight]
  exact names x

def scale (a : ℕ) := 8*(a+1)

def overhead (a : ℕ) := 22+11*2^a

theorem distinct_weight (a : ℕ) (l : List ℕ) :
    scale a * l.dedup.length ≤ scale a * 2^a + 8*(l.map Nat.size).sum := by
  let R := l.filter fun i => decide (2^a ≤ i)
  have he : l.toFinset ⊆ range (2^a) ∪ R.toFinset := by
    intro i hi
    by_cases h : i < 2^a
    · exact mem_union_left _ (mem_range.mpr h)
    exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hi,decide_eq_true (le_of_not_gt h)⟩))
  have hl : l.dedup.length ≤ 2^a + R.length := by
    rw [← List.card_toFinset]
    refine ((card_le_card he).trans (card_union_le ..)).trans ?_
    rw [card_range]
    exact Nat.add_le_add_left R.toFinset_card_le _
  refine (Nat.mul_le_mul_left (scale a) hl).trans ?_
  rw [mul_add]
  apply Nat.add_le_add_left
  rw [scale,mul_assoc]
  exact Nat.mul_le_mul_left 8 (large_names a l)

theorem heavy_weight (a : ℕ) {C : Clause ℕ} (h : heavy m C) :
    scale a * (m - overhead a) ≤ (scale a+11)*weight C := by
  have hl : 8*((varsOf C).map Nat.size).sum ≤ weight C :=
    Nat.mul_le_mul_left 8 (((List.dedup_sublist (C.map Prod.fst)).map Nat.size).sum_le_sum
      fun _ _ => Nat.zero_le _)
  have hs : scale a * (varsOf C).length ≤ scale a * 2^a + weight C :=
    distinct_weight a _
  have hm : m ≤ weight C + 11*(varsOf C).length + 22 := by
    unfold heavy cost at h
    omega
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  unfold overhead
  nlinarith only [Nat.mul_le_mul_left (scale a) hm,hs]

theorem core_weight (a m : ℕ) (φ : CNF ℕ) :
    (core m φ).length * (scale a * (m - overhead a)) ≤
      (scale a+11)*(φ.map weight).sum := by
  induction φ with
  | nil => simp [core]
  | cons C φ ih =>
    rw [List.map_cons,List.sum_cons,mul_add]
    unfold core
    rw [List.filter_cons]
    by_cases h : heavy m C
    · rw [ite_eq_left (by simp [h]),List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add (heavy_weight a h) ih
    rw [ite_eq_right (by simp [h])]
    exact ih.trans (Nat.le_add_left ..)

theorem core_bound (a m : ℕ) (P : Word) :
    (core m (formula (P ++ reset))).length * (scale a * (m - overhead a)) ≤
      (scale a+11)*(P.length+11) := by
  refine (core_weight a m _).trans (Nat.mul_le_mul_left _ ?_)
  simpa only [List.length_append,reset_length] using weight_le (P ++ reset)

theorem relative {a c : ℕ} (ha : 22*c ≤ scale a)
    (hm : 2*(c+1)*overhead a ≤ m) :
    (scale a+11)*(c*m) ≤ (c+1)*(scale a*(m-overhead a)) := by
  have hs : overhead a ≤ m :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(c+1))).trans hm
  nlinarith only [Nat.mul_le_mul_right m ha,Nat.mul_le_mul_left (scale a) hm,
    congrArg (fun x => (c+1)*scale a*x) (Nat.sub_add_cancel hs)]

theorem core_relative {c : ℕ} (P : Word) (hm : 2*(c+1)*overhead (3*c) ≤ m) :
    (core m (formula (P ++ reset))).length * (c*m) ≤ (c+1)*(P.length+11) := by
  let a := 3*c
  have he := relative (by unfold a scale;omega : 22*c ≤ scale a) hm
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < scale a+11)
  nlinarith only [Nat.mul_le_mul_left (core m (formula (P ++ reset))).length he,
    Nat.mul_le_mul_left (c+1) (core_bound a m P)]

end Suffix

end CloudGeometry

end QGCT.Cycles
