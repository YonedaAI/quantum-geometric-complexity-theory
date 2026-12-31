module

public import QGCT.Sight.Panels

/-!
# The exact common input length and a logarithmic bound on address costs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Sight

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Catalog.Split
variable {n : ℕ}

def tagCost (i : ℕ) := 8*i.size + 11
def size (n : ℕ) := ((List.finRange (n+1)).map (fun i => tagCost i.val)).sum + 11
def spare (n : ℕ) := size n - (n+1)
def length (n : ℕ) := n+1 + spare n

theorem encodedUnits (l : List (Literal ℕ)) :
    (encCNF (l.map (fun a => [a]))).length = (l.map (fun a => tagCost a.1)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (encCNF (atom a.1 a.2 ++ t.map (fun v => [v]))).length = _
    rw [concat,List.length_append,atom_length,ih]
    simp only [List.map_cons,List.sum_cons,tagCost,Encoding.encNat_apply,Nat.size_eq_bits_len]

theorem size_eq (z : BitString (n+1)) (b : Bool) : (word z b).length = size n := by
  rw [word,panel,concat,List.length_append,units,encodedUnits,atom_length,List.ofFn_eq_map,List.map_map]
  rfl

theorem size_bounds (n : ℕ) : n+1 ≤ size n ∧ size n ≤ (n+1)*tagCost n + 11 := by
  let l := List.finRange (n+1)
  have lo : (l.map (fun _ => 1)).sum ≤ (l.map (fun i => tagCost i.val)).sum :=
    List.sum_le_sum (fun i _ => by unfold tagCost; omega)
  have hi : (l.map (fun i => tagCost i.val)).sum ≤ (l.map (fun _ => tagCost n)).sum := by
    apply List.sum_le_sum
    intro i _
    have := Nat.size_le_size (show i.val ≤ n from Nat.le_of_lt_succ i.isLt)
    unfold tagCost
    omega
  simp only [List.map_const',List.sum_replicate,l,List.length_finRange,smul_eq_mul,mul_one] at lo hi
  unfold size
  omega

theorem length_eq (n : ℕ) : length n = size n := Nat.add_sub_of_le (size_bounds n).1

theorem actual (z : BitString (n+1)) (b : Bool) : (word z b).length = length n :=
  (size_eq z b).trans (length_eq _).symm
end QGCT.Sight
