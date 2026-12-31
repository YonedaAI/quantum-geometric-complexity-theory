module

public import QGCT.Cycles.SatCloudBook

/-!
# Rank bounds from the shorter side of every raw cut

On the left the record determines a row. On the right the record
can depend on the left parsing mode. A direct matrix factorization
uses a separate copy of the right record space for each mode.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

variable {K : Type*} [Field K]

def response (k m : ℕ) (v : Prop → K) : Matrix (BitString k) (BitString m) K :=
  Matrix.of fun x y => v (List.ofFn x ++ List.ofFn y ∈ sat.language)

theorem height (v : Prop → K) (hq : 1 ≤ q) (k m : ℕ) :
    (response k m v).rank ≤ Fintype.card (Mode × Book q k) := by
  let A : Matrix (Mode × Book q k) (BitString m) K :=
    Matrix.of fun i y =>
      v (compatible i.2 (record q m (right i.1 (List.ofFn y))) (flags i.1 (List.ofFn y)))
  let e (x : BitString k) := (mode (List.ofFn x),record q k (left (List.ofFn x)))
  have he : response k m v = A.submatrix e id := by
    ext x y
    exact congrArg v (propext (compatible_iff hq
      (List.length_ofFn (f := x)) (List.length_ofFn (f := y)))).symm
  rw [he]
  exact (rank_submatrix_le_of_finite_width A e id).trans (rank_le_card_height _)

abbrev Channels (q m : ℕ) := Mode × Book q m × Flags

def readout (q : ℕ) (a : Mode) (y : BitString m) : Book q m × Flags :=
  (record q m (right a (List.ofFn y)),flags a (List.ofFn y))

def U (q k m : ℕ) (v : Prop → K) : Matrix (BitString k) (Channels q m) K :=
  Matrix.of fun x i => if mode (List.ofFn x) = i.1 then
    v (compatible (record q k (left (List.ofFn x))) i.2.1 i.2.2) else 0

def V (K : Type*) [Field K] (q m : ℕ) : Matrix (Channels q m) (BitString m) K :=
  Matrix.of fun i y => if readout q i.1 y = i.2 then 1 else 0

theorem factor (v : Prop → K) (hq : 1 ≤ q) (k m : ℕ) :
    response k m v = U q k m v * V K q m := by
  ext x y
  let i : Channels q m := (mode (List.ofFn x),readout q (mode (List.ofFn x)) y)
  rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
  · change v (List.ofFn x ++ List.ofFn y ∈ sat.language) = _
    rw [U,V,Matrix.of_apply,Matrix.of_apply,ite_eq_left rfl,ite_eq_left rfl,mul_one]
    exact congrArg v (propext (compatible_iff hq
      (List.length_ofFn (f := x)) (List.length_ofFn (f := y)))).symm
  intro j _ hne
  rw [U,V,Matrix.of_apply,Matrix.of_apply]
  by_cases h : mode (List.ofFn x) = j.1
  · have hh : readout q j.1 y ≠ j.2 :=
      fun he => hne (Prod.ext h.symm (he.symm.trans (congrArg (fun a => readout q a y) h.symm)))
    rw [ite_eq_right hh,mul_zero]
  rw [ite_eq_right h,zero_mul]

theorem breadth (v : Prop → K) (hq : 1 ≤ q) (k m : ℕ) :
    (response k m v).rank ≤ Fintype.card (Channels q m) := by
  rw [factor v hq]
  exact (rank_mul_le_left ..).trans (rank_le_card_width _)

theorem mode_card : Fintype.card Mode = 324 := by
  simp [Mode,Fintype.card_option]

theorem flags_card : Fintype.card Flags = 8 := by
  simp [Flags]

def bound (q n : ℕ) := count q n + 12

theorem rank_bound (v : Prop → K) (hq : 1 ≤ q) (k m : ℕ) :
    (response k m v).rank ≤ 2^bound q (min k m) := by
  unfold bound
  rw [pow_add]
  rcases le_total k m with h|h
  · refine (height v hq k m).trans ?_
    rw [Fintype.card_prod,mode_card,book_card,min_eq_left h,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  refine (breadth v hq k m).trans ?_
  rw [Fintype.card_prod,mode_card,Fintype.card_prod,book_card,flags_card,min_eq_right h]
  calc
    _ = 2^count q m * (324*8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

theorem reject_bound (K : Type*) [Field K] (hq : 1 ≤ q) (n k : ℕ) :
    (reject K sat.language n k).rank ≤ 2^bound q (min k (n-k)) :=
  rank_bound (fun p => if p then (0:K) else 1) hq _ _

theorem accept_bound (K : Type*) [Field K] (hq : 1 ≤ q) (n k : ℕ) :
    (accept K sat.language n k).rank ≤ 2^bound q (min k (n-k)) :=
  rank_bound (fun p => if p then (1:K) else 0) hq _ _


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
