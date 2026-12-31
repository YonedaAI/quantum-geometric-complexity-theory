module

public import QGCT.BooleanSemantics.Sharpness
import Mathlib.Algebra.CharP.Lemmas

/-!
# A sharp characteristic-two lift

In every nontrivial commutative ring, the order of contact with a constant
on a line is bounded by the degree of a nonconstant restriction. This yields
a lower bound of `Nat.clog 2 k` on binary depth. In characteristic two the
Frobenius map attains it with just one repeated-input AND gate per doubling.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Cslib Cslib.Circuits Polynomial
open Cslib.Circuits.Boolean (signature interpretation Op)
open Cslib.BitString (bitPoint bitVal boolIdeal eval_multilinearExtension
  mem_boolIdeal_iff_forall_eval_bitPoint)

variable {R : Type*} [CommRing R] {n k s : ℕ} {c : Circuit signature n 1} {f : BooleanFunction n}

private theorem degree_compl (p : R[X]) : (1 - p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (by simp)

private theorem degree_mul_le {p q : R[X]} {a b : ℕ}
    (hp : p.natDegree ≤ 2 ^ a) (hq : q.natDegree ≤ 2 ^ b) :
    (p * q).natDegree ≤ 2 ^ (max a b + 1) := by
  refine natDegree_mul_le.trans ?_
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add (hp.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (hq.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

private theorem degree_gate (op : Op)
    (p : Fin (signature.Arity op) → R[X]) (d : Fin (signature.Arity op) → ℕ)
    (h : ∀ i, (p i).natDegree ≤ 2 ^ d i) :
    (liftedGates R[X] op p).natDegree ≤ 2 ^ binaryGates op d := by
  cases op with
  | const b => cases b <;> simp [liftedGates]
  | not => exact (degree_compl _).trans (h 0)
  | and => exact degree_mul_le (h 0) (h 1)
  | or =>
    exact (degree_compl _).trans
      (degree_mul_le ((degree_compl _).trans (h 0)) ((degree_compl _).trans (h 1)))

/-- Substituting affine polynomials gives degree at most two raised to the
binary depth, even with unrestricted sharing of earlier gates. -/
theorem trace_degree (p : Program signature n s) (z : Fin n → R[X])
    (hz : ∀ i, (z i).natDegree ≤ 1) (w : Wire n s) :
    (p.trace (liftedGates R[X]) z w).natDegree ≤
      2 ^ p.trace binaryGates (fun _ => 0) w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hz i
    | gate i => exact Fin.elim0 i
  | @gate s p line ih =>
    cases w with
    | input i => exact hz i
    | gate i =>
      cases i using Fin.lastCases with
      | cast i =>
        simp only [Program.trace_gateWire, Program.gateFunction_gate_castSucc]
        exact ih (.gate i)
      | last =>
        simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval]
        exact degree_gate line.op _ _ (fun i => ih (line.wires i))

/-- The characteristic-independent depth lower bound. -/
theorem ComputesLift.clog_le_binaryDepth [Nontrivial R] (hk : 0 < k)
    (hc : ComputesLift R k c f) {x y : BitString n} (hx : f x = false) (hy : f y = true) :
    Nat.clog 2 k ≤ binaryDepth c := by
  let z : Fin n → R[X] := fun i =>
    if x i = y i then bitVal R[X] (x i) else inward R (x i)
  have h₀ (i) : constantCoeff (z i) = bitVal R (x i) := by
    cases hx : x i <;> cases hy : y i <;> simp [z, hx, hy, inward]
  have h₁ : evalRingHom 1 ∘ z = bitPoint y := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [z, hx, hy, bitPoint, inward]
  have hz (i) : (z i).natDegree ≤ 1 := by
    cases hx : x i <;> cases hy : y i <;>
      simp [z, hx, hy, inward, (degree_compl (X : R[X])).trans (le_of_eq natDegree_X)]
  let p := c.eval (liftedGates R[X]) z 0
  have hp : p ≠ 0 := by
    have he : evalRingHom 1 p = 1 := by
      unfold p
      rw [eval_lifted_map, h₁, eval_lifted_bits, hc.computes R hk y, single_apply, hy]
      rfl
    intro h
    rw [h, map_zero] at he
    exact zero_ne_one he
  have hd : X ^ k ∣ p := by
    simpa only [p, hx, Cslib.BitString.bitVal_false, sub_zero] using
      hc.path_dvd_of_constant hk x h₀
  apply Nat.clog_le_of_le_pow
  have hdeg : p.natDegree ≤ 2 ^ binaryDepth c := trace_degree c.program z hz (c.outputs 0)
  refine le_trans ?_ hdeg
  by_contra! hk'
  exact (leadingCoeff_ne_zero.mpr hp) (coeff_natDegree.symm.trans (X_pow_dvd_iff.mp hd _ hk'))

theorem liftedComplexity_clog_lower (R : Type*) [CommRing R] [Nontrivial R] (hk : 0 < k)
    {x y : BitString n} (hx : f x = false) (hy : f y = true) :
    Nat.clog 2 k ≤ liftedComplexity R hk f := by
  classical
  obtain ⟨c, he, hc⟩ := Nat.find_spec (exists_computesLift R hk f)
  exact ((hc.clog_le_binaryDepth hk hx hy).trans
    (pathOutput_pair_depth (R := R) c x y).2).trans_eq he

/-- A repeated squaring chain realized by repeated-input AND gates. -/
def squareWire : ℕ → Circuit signature 1 1
  | 0 => Circuit.id signature 1
  | t + 1 => (Circuit.oneGate (σ := signature) .and (fun _ => (0 : Fin 1))).comp (squareWire t)

@[simp] theorem squareWire_size (t : ℕ) : (squareWire t).size = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [squareWire, ih]

@[simp] theorem squareWire_eval (t : ℕ) (x : BitString 1) :
    (squareWire t).eval interpretation x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [squareWire, Circuit.eval_comp, ih]
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp [interpretation]

theorem squareWire_lifted (t : ℕ) (x : Fin 1 → R) :
    (squareWire t).eval (liftedGates R) x 0 = (x 0) ^ (2 ^ t) := by
  induction t with
  | zero => simp [squareWire]
  | succ t ih =>
    rw [squareWire, Circuit.eval_comp, Circuit.eval_oneGate, pow_succ (2 : ℕ), pow_mul]
    simp only [liftedGates, ih, sq]

theorem outputPoly_square (R : Type*) [CommRing R] (t : ℕ) (c : Circuit signature n 1) :
    outputPoly R ((squareWire t).comp c) = (outputPoly R c) ^ (2 ^ t) := by
  rw [outputPoly, Circuit.eval_comp, squareWire_lifted]
  rfl

/-- In characteristic two each squaring doubles the order of idempotence. -/
theorem computesLift_square (R : Type*) [CommRing R] [CharP R 2] (hk : 0 < k)
    (hc : c.Computes interpretation (single f)) :
    ComputesLift R k ((squareWire (Nat.clog 2 k)).comp c) f := by
  have he : Ideal.Quotient.mk (boolIdeal (Fin n) R) (outputPoly R c) =
      Ideal.Quotient.mk (boolIdeal (Fin n) R)
        (Cslib.BitString.multilinearExtension fun x => bitVal R (f x)) := by
    rw [Ideal.Quotient.eq, mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    rw [map_sub, outputPoly_represents R c x]
    simp only [hc x, single_apply, eval_multilinearExtension, sub_self]
  let t := Nat.clog 2 k
  have hdef := (outputPoly_represents R c).defect
  have hpow := Ideal.pow_mem_pow hdef (2 ^ t)
  rw [sub_pow_char_pow, ← pow_mul, mul_comm 2 (2 ^ t), pow_mul] at hpow
  rw [ComputesLift, outputPoly_square, ← he]
  apply reduceCube_injective_on_idempotents hk
  · exact idempotent_mk_iff.mpr
      (Ideal.pow_le_pow_right (Nat.le_pow_clog (by decide : 1 < 2) k) hpow)
  · exact (idempotent_mk_iff.mpr hdef).map _
  · rw [reduceCube_mk, reduceCube_cubeSection, map_pow]
    have hpos := Nat.pow_pos (by decide : 0 < 2) (n := Nat.clog 2 k)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [ht]
    exact (idempotent_mk_iff.mpr hdef).pow_succ_eq _

theorem liftedComplexity_charTwo_upper (R : Type*) [CommRing R] [CharP R 2]
    (hk : 0 < k) (f : BooleanFunction n) :
    liftedComplexity R hk f ≤ complexity interpretation (single f) + Nat.clog 2 k := by
  classical
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  exact Nat.find_min' (exists_computesLift R hk f)
    ⟨_, by rw [Circuit.size_comp, squareWire_size, hs], computesLift_square R hk hc⟩

/-- The exact price of lifting a coordinate projection in characteristic two. -/
theorem liftedComplexity_projection_charTwo (R : Type*) [CommRing R] [Nontrivial R]
    [CharP R 2] (hk : 0 < k) (i : Fin n) :
    liftedComplexity R hk (fun x => x i) = Nat.clog 2 k := by
  apply le_antisymm
  · have hc : (Circuit.wiring signature (fun _ : Fin 1 => i)).Computes interpretation
        (single (fun x => x i)) := fun _ => rfl
    refine (liftedComplexity_charTwo_upper R hk _).trans ?_
    have h := complexity_le_of_computes _ hc
    rw [Circuit.size_wiring] at h
    omega
  · exact liftedComplexity_clog_lower R hk (x := fun _ => false) (y := fun _ => true) rfl rfl

end QGCT.BooleanSemantics
