module

public import QGCT.Cycles.SatCloudDense

/-!
# An address budget for every raw word

The three nested delimiter layers give a factor of eight even if a
frame is truncated. Distinct large names consume this budget, while
there are few available short names.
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


open QGCT.Deletion (formula clause parse)

theorem one_name (s : Word) : 2*(ofBits (undelimit s)).size ≤ s.length := by
  have h : (ofBits (undelimit s)).size ≤ (undelimit s).length := by
    rw [← Nat.size_eq_bits_len,← Encoding.encNat_apply]
    exact length_encNat_ofBits_le _
  have := length_undelimit_add_dropDelimited_le s
  omega

theorem clause_names (w : Word) :
    4*((clause w).map fun l => l.1.size).sum ≤ w.length := by
  refine le_trans ?_ (sizes w)
  rw [show 4 = 2*2 by rfl,mul_assoc]
  apply Nat.mul_le_mul_left
  unfold clause
  rw [List.map_map,← List.sum_map_mul_left]
  exact List.sum_le_sum (fun s _ => one_name s)

theorem names (x : Word) : 8*((formula x).vars.map Nat.size).sum ≤ x.length := by
  refine le_trans ?_ (sizes x)
  rw [show 8 = 2*4 by rfl,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [CNF.vars,parse,List.map_map,List.map_flatten,List.sum_flatten,
    List.map_map,List.map_map,← List.sum_map_mul_left]
  exact List.sum_le_sum (fun s _ => clause_names s)

def distinct (x : Word) := (formula x).vars.toFinset.card

def ceiling (n a : ℕ) := 2^a + n / (8*(a+1))

theorem large_names (a : ℕ) (l : List ℕ) :
    (a+1)*(l.filter fun i => decide (2^a ≤ i)).length ≤ (l.map Nat.size).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    by_cases h : 2^a ≤ i
    · rw [ite_eq_left (by simp [h]),List.length_cons,mul_add,mul_one]
      have := Nat.lt_size.mpr h
      omega
    rw [ite_eq_right (by simp [h])]
    omega

theorem distinct_le (x : Word) (a : ℕ) : distinct x ≤ ceiling x.length a := by
  let l := (formula x).vars
  let R := l.filter fun i => decide (2^a ≤ i)
  have he : l.toFinset ⊆ range (2^a) ∪ R.toFinset := by
    intro i hi
    by_cases h : i < 2^a
    · exact mem_union_left _ (mem_range.mpr h)
    exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hi,decide_eq_true (le_of_not_gt h)⟩))
  refine ((card_le_card he).trans (card_union_le ..)).trans ?_
  rw [card_range,ceiling]
  apply Nat.add_le_add_left
  apply R.toFinset_card_le.trans
  rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,mul_assoc]
  exact (Nat.mul_le_mul_left 8 (large_names a l)).trans (names x)


end CloudGeometry

end QGCT.Cycles
