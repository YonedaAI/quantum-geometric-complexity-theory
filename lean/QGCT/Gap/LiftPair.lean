module

public import QGCT.Gap.LiftScale

/-!
# A cheap and a large expensive family with exactly the same local costs

The cheap function uses a constant inner truth table. No coordinate
is lost. Every batch size, every attaining integer price budget and
the entire two-row integer price spectrum agree across the family.
One unrestricted submodular price already separates the two sides.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube Colors

variable {n k m : ℕ} {f : BooleanFunction (n+1)}

def simple (f : BooleanFunction (n+1)) (k : ℕ) : BooleanFunction (width n k) :=
  transfer f (fun _ : BitString k => false)

theorem simple_member (hf : UsesEveryBit f) (hk : 2 ≤ k) : member f _ (simple f k) :=
  ⟨transfer_essential hf hk _,⟨sameClass f _⟩⟩

theorem simple_cost (f : BooleanFunction (n+1)) (k : ℕ) :
    poolCost {simple f k} ≤ poolCost {f} + (41*k+101) := by
  have hu := transfer_upper f (fun _ : BitString k => false) 1
  simp only [batchCost_one,one_mul] at hu
  have hh : poolCost ({fun _ => false} : Pool k) ≤ 1 := cost_from_inputs (Synthesis.const false)
  unfold simple
  omega

theorem simple_quadratic (hk : 48 ≤ k) (hc : poolCost {f} ≤ 5*(n+2)^2+15) :
    poolCost {simple f k} ≤ 5*(width n k+1)^2+15 := by
  apply (simple_cost f k).trans
  have hl : n+k ≤ width n k := by unfold width; omega
  have hu := Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) 2
  nlinarith

theorem split_arity (hm : 96 ≤ m) :
    ∃ n, width n (m/2) = m ∧ m ≤ 3*n := by
  let k := m/2
  have hk : 48 ≤ k := by unfold k; omega
  have h₁ := cube_estimate hk
  have h₂ : k+4 ≤ 2^(k/3-3) := by
    have he : 2^(k/3) = 2^(k/3-3)*8 := by
      rw [show (8:ℕ) = 2^3 by rfl,← pow_add,show k/3-3+3 = k/3 by omega]
    omega
  have h₃ : bits k ≤ k/3-3 := Nat.clog_le_of_le_pow h₂
  have hm' : 2*k ≤ m := by unfold k; omega
  refine ⟨m-(k+(bits k+3)),?_,?_⟩
  · change _ + (k+(bits k+3)) = m
    omega
  omega

theorem quadratic_lt_exp (hm : 96 ≤ m) : 5*(m+1)^2+15 < 2^(m/2/3) := by
  have h (q : ℕ) (hq : 16 ≤ q) : 180*(q+1)^2+15 < 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih => rw [pow_succ 2 q]; nlinarith
  apply lt_of_le_of_lt _ (h (m/2/3) (by omega))
  have hl := Nat.pow_le_pow_left (by omega : m+1 ≤ 6*(m/2/3+1)) 2
  linarith only [hl]

structure Separated (f : BooleanFunction m) (h : BooleanFunction m) : Prop where
  gate : complexity interpretation (single f) < complexity interpretation (single h)
  price : maximumPrice {f} < maximumPrice {h}
  batches : ∀ N, 0 < N → batchCost {f} N < batchCost {h} N

theorem separated {f h : BooleanFunction m} (hm : 96 ≤ m)
    (hf : poolCost {f} ≤ 5*(m+1)^2+15) (hh : Lower (m/2) h) : Separated f h := by
  have hu := hf.trans_lt (quadratic_lt_exp hm)
  have hv (N : ℕ) (hN : 0 < N) : batchCost {f} N < batchCost {h} N :=
    ((batchCost_upper _ _).trans_lt (Nat.mul_lt_mul_of_pos_left hu hN)).trans_le (hh.batch N)
  refine ⟨by simpa only [singleton_cost_one] using hv 1 Nat.one_pos,?_,hv⟩
  apply lt_of_le_of_lt (Voting.maximum_complexity f)
  apply lt_of_lt_of_le _ hh.price
  rw [← cost_single]
  exact_mod_cast hu


end QGCT.Gap.Slices.Lift
