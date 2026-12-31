module

public import QGCT.Masking.QueryPairsIntegration

/-!
# Pointwise circuit and price consequences of invisible derivatives

Each coordinate difference of an invisible candidate is the XOR
of two translates of a reference entry. Integration gives the same
linear-in-width overhead at either resource measure. The reference
table may vary with the direction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments QGCT.Voting QGCT.Batch
open Cslib.Circuits.Boolean (interpretation)
open scoped Classical

namespace Coherent.Pairs

open Witness
open Noise (oneBit)

variable {n q s : ℕ} {x : BooleanFunction n} {F : Finset (BooleanFunction n)}

def allowance (n s : ℕ) := 1 + n*(2*(n+s)+10)

theorem translated_gate (f : BooleanFunction n) (a : BitString n) :
    size (translates f a) ≤ n + size f :=
  (complexity_comp_le (I := interpretation) (shift a) (single f)).trans
    (Nat.add_le_add_right (shift_size a) _)

theorem translated_price (f : BooleanFunction n) (a : BitString n) :
    score (translates f a) ≤ n + score f :=
  (maximum_singleton (shift a) f).trans
    (add_le_add_left ((maximum_cost _).trans (Nat.cast_le.mpr (shift_coordinates a))) _)

theorem pair_bounds (f : BooleanFunction n) (a b : BitString n) :
    size (pairTable f a b) ≤ 2*(n+size f)+4 ∧
    score (pairTable f a b) ≤ 2*(n+score f)+4 := by
  rw [two_mul,two_mul]
  exact ⟨(Boolean.complexity_xor_le _ _).trans (Nat.add_le_add_right
      (Nat.add_le_add (translated_gate f a) (translated_gate f b)) _),
    (Noise.combine_price _ _).trans (add_le_add_left
      (add_le_add (translated_price f a) (translated_price f b)) _)⟩

theorem in_family (h : ¬ Visible F x) (i : Fin n) : axis x i ∈ family F := by
  have he : axis x i = pairTable x (origin _) (oneBit i) := by
    funext y
    simp [axis,Noise.diff,Noise.combine,pairTable,translates]
  rw [he]
  exact Classical.byContradiction fun hh => h ⟨_,_,hh⟩

theorem size_of_invisible (h : ¬ Visible (Table.circuits n s) x) :
    size x ≤ allowance n s := by
  have hh (i : Fin n) : size (axis x i) + 6 ≤ 2*(n+s)+10 := by
    obtain ⟨f,hf,a,b,he⟩ := mem_family.mp (in_family h i)
    rw [← he]
    have := (pair_bounds f a b).1
    have := (Table.in_circuits _).mp hf
    omega
  apply (integrate x).1.trans
  unfold allowance
  exact Nat.add_le_add_left (by simpa using (sum_le_sum (s := univ) fun i _ => hh i)) _

theorem price_of_invisible (h : ¬ Visible (Table.prices n s) x) :
    batchSize x ≤ allowance n s := by
  have hh (i : Fin n) : score (axis x i) + 6 ≤ 2*((n:ℝ)+s)+10 := by
    obtain ⟨f,hf,a,b,he⟩ := mem_family.mp (in_family h i)
    rw [← he]
    have hv : score f ≤ s := (Table.in_prices _).mp hf
    linarith only [hv,(pair_bounds f a b).2]
  apply Nat.ceil_le.mpr
  apply (integrate x).2.trans
  unfold allowance
  push_cast
  exact add_le_add_right (by simpa [mul_add] using (sum_le_sum (s := univ) fun i _ => hh i)) _

def gateOrder (n s : ℕ) := circuitBits n s + 2*n + 1

def priceOrder (n s : ℕ) := classExponent n s + 2*n + 1

theorem enough {k : ℕ} (hc : #F ≤ 2^k) : #(family F)+1 ≤ 2^(k+2*n+1) := by
  apply ((family_card F).trans (Nat.mul_le_mul_right _ hc)).trans_lt
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem recover_size (h : ¬ Gains (Table.circuits n s) (gateOrder n s) x) :
    size x ≤ allowance n s :=
  size_of_invisible fun hv => h (hv.gains (enough (Table.circuits_card ..)))

theorem recover_price (h : ¬ Gains (Table.prices n s) (priceOrder n s) x) :
    batchSize x ≤ allowance n s :=
  price_of_invisible fun hv => h (hv.gains (enough (Table.prices_card ..)))

theorem exact_bound (hn : 0 < n) (hs : 2*n ≤ s) (x : BooleanFunction n) :
    (allowance n s < size x → Gains (Table.circuits n s) (cost s) x) ∧
    (Gains (Table.circuits n s) (cost s) x → s < size x) :=
  ⟨fun hh => (complete hn hs le_rfl).1.mpr (Classical.byContradiction fun h =>
    hh.not_ge (size_of_invisible h)),Gains.hard⟩

end Coherent.Pairs

end QGCT.Masking
