module

public import QGCT.Quantum.CommunicationMarginal
public import QGCT.Quantum.Observable
public import QGCT.Quantum.CommunicationIndex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Quantum random access codes with arbitrary prior entanglement

A message encodes a table of N bits. Given an index, Bob chooses a joint
measurement of the message and his private register. We bound the square
of his mean total bias by 4 b N for b transmitted qubits. The bound averages
over uniform tables, including both signs, and allows a different error
probability for each bit in each table.

The proof compares two estimates of high moments. Symmetry and Jensen give
the lower estimate. Cancellation of signed words and a common marginal
give the upper estimate. The zero-message case follows by no signalling.
-/

@[expose] public section

noncomputable section

open Finset Cslib

namespace QGCT.Quantum

private lemma even_mean_le {D : Type*} [Fintype D] [Nonempty D] (f : D → ℝ) (k : ℕ) :
    (((Fintype.card D : ℝ)⁻¹ * ∑ d, f d) ^ 2) ^ k ≤
      (Fintype.card D : ℝ)⁻¹ * ∑ d, (f d ^ 2) ^ k := by
  have hD : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have hw : (∑ _ : D, (Fintype.card D : ℝ)⁻¹) = 1 := by
    simp [hD]
  have h := ((even_two_mul k).convexOn_pow (𝕜 := ℝ)).map_sum_le
    (p := f) (fun d _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hw (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, ← mul_sum, pow_mul] using h

namespace OneWay

variable {X Y A M B I : Type*} [Fintype A] [Fintype M] [Fintype B]
  [DecidableEq M] [DecidableEq B] [Fintype I] [DecidableEq I]

/-- Expected total bias, summed over all possible index queries and averaged
over the uniform table. Each term is twice the success probability minus one. -/
def indexScore (P : OneWay X Y A M B) (x : (I → Bool) → X) (y : I → Y) : ℝ :=
  (Fintype.card (I → Bool) : ℝ)⁻¹ * ∑ d : I → Bool,
    ∑ i, bitSign (d i) * (2 * P.accept (x d) (y i) - 1)

omit [DecidableEq I] in
private lemma score_observable (P : OneWay X Y A M B) (z : X) (y : I → Y) (d : I → Bool) :
    (∑ i, bitSign (d i) * (2 * P.accept z (y i) - 1)) =
      ∑ a, prob (signedSum (fun i => observable (P.measure (y i))) d) (P.send z a) := by
  have he (a : A) :
      prob (signedSum (fun i => observable (P.measure (y i))) d) (P.send z a) =
      ∑ i, bitSign (d i) * prob (observable (P.measure (y i))) (P.send z a) := by
    simp only [signedSum, prob, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp only [he, prob_observable]
  rw [sum_comm (γ := A)]
  simp only [← mul_sum, sum_sub_distrib, P.normalized, accept]

/-- Moment estimate for each positive integer order, and trivially at zero. -/
theorem indexScore_moment (P : OneWay X Y A M B) (x : (I → Bool) → X) (y : I → Y) (k : ℕ) :
    (P.indexScore x y ^ 2) ^ k ≤
      (Fintype.card M : ℝ) ^ 2 * ((k : ℝ) * Fintype.card I) ^ k := by
  let T (i : I) := observable (P.measure (y i))
  let v (d : I → Bool) := P.send (x d)
  let w := P.send (x (fun _ => false))
  have hs (i : I) : (T i).IsSymmetric := observable_symmetric _
  have hc (i : I) (u) : ‖T i u‖ ≤ ‖u‖ := observable_contraction _ _
  let f (d : I → Bool) := ∑ a, prob (signedSum T d) (v d a)
  have hl (d : I → Bool) : (f d ^ 2) ^ k ≤ ∑ a, ‖(signedSum T d ^ k) (v d a)‖ ^ 2 :=
    symmetric_even_moment_lower (signedSum_symmetric hs d) (v d) (P.normalized _) k
  have hu := entangled_moment_upper v w (P.normalized _) (fun d => P.privateFixed _ _) hs hc k
  simp only [indexScore, score_observable]
  apply (even_mean_le f k).trans
  apply le_trans (mul_le_mul_of_nonneg_left ((sum_le_sum (fun d _ => hl d)).trans hu)
    (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [mul_assoc (↑(Fintype.card (I → Bool)) : ℝ), inv_mul_cancel_left₀ (by positivity)]

theorem indexScore_no_message [Unique M] (P : OneWay X Y A M B)
    (x : (I → Bool) → X) (y : I → Y) : P.indexScore x y = 0 := by
  let z := x (fun _ => false)
  have he (d : I → Bool) :
      (∑ i, bitSign (d i) * (2 * P.accept (x d) (y i) - 1)) =
      ∑ i, bitSign (d i) * (2 * P.accept z (y i) - 1) := by
    rw [score_observable, score_observable P z]
    exact no_message_prob_eq _ _ (P.privateFixed _ _)
      (signedSum_symmetric (fun i => observable_symmetric _) d)
  simp only [indexScore, he]
  rw [sum_comm]
  simp only [← sum_mul, sum_bitSign_eq_zero, zero_mul, sum_const_zero, mul_zero]

variable {b : ℕ}

/-- Average-case, entanglement-assisted quantum random access bound. -/
theorem indexScore_sq_le (P : OneWay X Y A (BitString b) B)
    (x : (I → Bool) → X) (y : I → Y) :
    P.indexScore x y ^ 2 ≤ 4 * b * (Fintype.card I : ℝ) := by
  by_cases hb : b = 0
  · subst b
    simp [indexScore_no_message]
  have h := P.indexScore_moment x y b
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) hb).mp
  apply h.trans
  rw [mul_assoc, mul_pow (4 : ℝ)]
  have he : (Fintype.card (BitString b) : ℝ) ^ 2 = (4 : ℝ) ^ b := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm b 2]
    rw [pow_mul]
    norm_num
  rw [he]

/-- Probability of answering the bit query correctly. -/
def success (P : OneWay X Y A M B) (x : X) (y : Y) (answer : Bool) : ℝ :=
  if answer then P.accept x y else 1 - P.accept x y

/-- Worst-case error at most ε on a Boolean relation. -/
def ComputesWithError (P : OneWay X Y A M B) (f : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, 1 - ε ≤ P.success x y (f x y)

/-- The bias estimate as a lower bound on the size of a quantum random
access code. Only the mean success probability needs to exceed the threshold. -/
theorem average_access_bias_bound (P : OneWay X Y A (BitString b) B)
    (x : (I → Bool) → X) (y : I → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : (Fintype.card (I → Bool) : ℝ) * Fintype.card I * ((1 + δ) / 2) ≤
      ∑ d : I → Bool, ∑ i, P.success (x d) (y i) (d i)) :
    δ ^ 2 * Fintype.card I ≤ 4 * (b : ℝ) := by
  have hD : (0 : ℝ) < Fintype.card (I → Bool) := by positivity
  have he (d : I → Bool) (i : I) :
      bitSign (d i) * (2 * P.accept (x d) (y i) - 1) =
        2 * P.success (x d) (y i) (d i) - 1 := by
    cases d i <;> simp [success, bitSign]
    ring
  have hscore : δ * Fintype.card I ≤ P.indexScore x y := by
    rw [indexScore, le_inv_mul_iff₀ hD]
    simp only [he, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith
  by_cases hn : Fintype.card I = 0
  · simp [hn]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Fintype.card I by positivity)
  calc
    _ = (δ * Fintype.card I) ^ 2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hscore _).trans (P.indexScore_sq_le x y)

/-- A protocol that succeeds with average probability at least 2/3 on
uniform tables and uniform requested bits uses at least N/36 qubits. -/
theorem average_access_bound (P : OneWay X Y A (BitString b) B)
    (x : (I → Bool) → X) (y : I → Y)
    (hs : (Fintype.card (I → Bool) : ℝ) * Fintype.card I * (2 / 3) ≤
      ∑ d : I → Bool, ∑ i, P.success (x d) (y i) (d i)) : Fintype.card I ≤ 36 * b := by
  have h := P.average_access_bias_bound x y (δ := 1 / 3) (by norm_num) (by
    rw [show (1 + 1 / 3 : ℝ) / 2 = 2 / 3 by norm_num]
    exact hs)
  have he : (Fintype.card I : ℝ) ≤ 36 * b := by linarith
  exact_mod_cast he

/-- Transfer the average-case bound to a relation containing the entire
indexing table as a submatrix. -/
theorem ComputesWithError.access_bound {P : OneWay X Y A (BitString b) B}
    {f : X → Y → Bool} (hP : P.ComputesWithError f (1 / 3))
    (x : (I → Bool) → X) (y : I → Y) (h : ∀ d i, f (x d) (y i) = d i) :
    Fintype.card I ≤ 36 * b := by
  apply P.average_access_bound x y
  calc
    _ = ∑ _ : I → Bool, ∑ _ : I, (2 / 3 : ℝ) := by simp [mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun d _ => sum_le_sum fun i _ => ?_
      rw [← h d i, show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num]
      exact hP _ _

end OneWay

open QGCT.BooleanSemantics

variable {m n b : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

/-- Bounded-error quantum communication for directed Hamiltonian cycle,
for every partition by rows. Bob may choose any joint measurement on the
entangled private register and the one message that he receives. -/
theorem hamiltonian_bounded_error_qubits {S : Finset (Fin m)}
    {P : SplitProtocol (rowSplit S) A (BitString b) B}
    (hP : P.ComputesWithError (splitRelation (rowSplit S) (directedHamiltonian m)) (1 / 3)) :
    S.card * Sᶜ.card ≤ 36 * b := by
  obtain ⟨x, y, h⟩ := exists_hamiltonian_index S
  rw [card_compl, Fintype.card_fin]
  simpa using hP.access_bound x y h

/-- On a balanced 2n-vertex row partition this requires quadratically many
qubits even with error probability 1/3. -/
theorem hamiltonian_balanced_bounded_error_qubits {S : Finset (Fin (2 * n))}
    {P : SplitProtocol (rowSplit S) A (BitString b) B}
    (hP : P.ComputesWithError (splitRelation (rowSplit S) (directedHamiltonian (2 * n))) (1 / 3))
    (hS : S.card = n) : n ^ 2 ≤ 36 * b := by
  have h := hamiltonian_bounded_error_qubits hP
  rw [card_compl, Fintype.card_fin, hS, show 2 * n - n = n by omega, ← sq] at h
  exact h

end QGCT.Quantum
