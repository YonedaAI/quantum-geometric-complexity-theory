module

public import QGCT.Masking.LayerFit

/-!
# Degree and circuit size of the reference function

The reference is a sum of products of input bits and compressed forms.
Its circuit cost is polynomial in the width whenever the exponential
of the block count is polynomial in the width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Layers

variable {m n b k t s l : ℕ} {I : Type*}

def gate (p : BitString n → ZMod 2) := size (fun x => bit.symm (p x))

theorem gate_const (n : ℕ) (c : ZMod 2) : gate (fun _ : BitString n => c) ≤ 1 :=
  (Synthesis.const (s := inputs n) _).complexity_le

theorem gate_bit (i : Fin n) : gate (fun x : BitString n => bit (x i)) ≤ 0 := by
  simp only [gate,Equiv.symm_apply_apply]
  exact (Synthesis.of_mem (s := inputs n) (f := fun x => x i) ⟨i,rfl⟩).complexity_le

theorem gate_mul (p q : BitString n → ZMod 2) :
    gate (fun x => p x * q x) ≤ gate p + gate q + 1 := by
  simp only [gate,bit_mul]
  exact Boolean.complexity_and_le _ _

theorem gate_add (p q : BitString n → ZMod 2) :
    gate (fun x => p x + q x) ≤ gate p + gate q + 4 := by
  simp only [gate,bit_add]
  exact Boolean.complexity_xor_le _ _

theorem gate_sum (S : Finset I) (p : I → BitString n → ZMod 2)
    (hp : ∀ i, gate (p i) ≤ b) :
    gate (fun x => ∑ i ∈ S, p i x) ≤ #S*(b+4)+1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using gate_const n 0
  | @insert i S hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact (gate_add (p i) (fun x => ∑ j ∈ S, p j x)).trans (by have := hp i; omega)

theorem gate_prod (S : Finset I) (p : I → BitString n → ZMod 2)
    (hp : ∀ i, gate (p i) ≤ b) :
    gate (fun x => ∏ i ∈ S, p i x) ≤ #S*(b+1)+1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using gate_const n 1
  | @insert i S hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact (gate_mul (p i) (fun x => ∏ j ∈ S, p j x)).trans (by have := hp i; omega)

theorem gate_factor (a : BitString (s*l)) (j : Fin s) : gate (factor a j) ≤ l*6+1 := by
  unfold factor
  have he := gate_sum univ (fun i : Fin l => fun x : BitString (s*l) =>
    bit (a (finProdFinEquiv (j,i))) * bit (x (finProdFinEquiv (j,i)))) (b := 2) (by
      intro i
      exact (gate_mul _ _).trans
        (Nat.add_le_add_right (Nat.add_le_add (gate_const _ _) (gate_bit _)) _))
  simpa using he

theorem gate_atom (a : BitString (s*l)) : gate (atom a) ≤ s*(l*6+2)+1 := by
  unfold atom
  simpa using gate_prod univ (factor a) (gate_factor a)

theorem Forms.row_size (F : Forms s l t) (j : Fin (count (s*l) t)) :
    gate (F.row j) ≤ pool s l t * (s*(l*6+2)+7)+1 := by
  have he := gate_sum univ (fun i y => bit (F.weights j i) * atom (F.seeds i) y)
    (b := s*(l*6+2)+3) (by
      intro i
      apply (gate_mul (fun _ => bit (F.weights j i)) (atom (F.seeds i))).trans
      have := gate_const (s*l) (bit (F.weights j i))
      have := gate_atom (F.seeds i)
      omega)
  simp only [card_univ,Fintype.card_fin] at he
  exact he

def budget (s l t : ℕ) :=
  count (s*l) t * (pool s l t * (s*(l*6+2)+7)+6)+1

theorem Forms.reference_size (F : Forms s l t) : size (reference F.row) ≤ budget s l t := by
  let k := count (s*l) t
  let m := s*l
  have he := gate_sum univ (fun i : Fin k => fun x : BitString (k+m) =>
    bit (front k m x i) * F.row i (back k m x)) (b := pool s l t * (s*(l*6+2)+7)+2) (by
      intro i
      have hi : gate (fun x => bit (front k m x i)) ≤ 0 := gate_bit (Fin.castAdd m i)
      have hj : gate (fun x => F.row i (back k m x)) ≤ pool s l t * (s*(l*6+2)+7)+1 :=
        (complexity_select (fun y => bit.symm (F.row i y)) (Fin.natAdd k)).trans (F.row_size i)
      exact (gate_mul (fun x => bit (front k m x i)) (fun x => F.row i (back k m x))).trans
        (by omega))
  simp only [card_univ,Fintype.card_fin] at he
  exact he

def ceiling (n : ℕ) := n * (n*n * (8*n+7)+6)+1

theorem ceiling_poly : PolynomiallyBounded ceiling := by unfold ceiling; fun_prop

theorem budget_le (hl : 0 < l) (hs : 2^s ≤ n) (hn : count (s*l) t+s*l ≤ n) :
    budget s l t ≤ ceiling n := by
  have hh : count (s*l) t ≤ n := by omega
  have hp : pool s l t ≤ n*n := Nat.mul_le_mul (by unfold count at hh;omega) hs
  have hu : s*(l*6+2) ≤ 8*n := by
    have : s ≤ s*l := Nat.le_mul_of_pos_right _ hl
    rw [mul_add,← mul_assoc]
    omega
  unfold ceiling budget
  gcongr

end Layers

end QGCT.Masking
