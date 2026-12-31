module

public import QGCT.BooleanSemantics.Circuits
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Taylor coefficients on all wires of a Boolean DAG

Preprocessing the inputs makes every gate of the original DAG locally constant
through degree `k - 1` at every Boolean point. This includes its input wires,
which are the designated outputs of the preprocessing circuit. Removing these
distinct zero rows improves the rank bound to `2 n ⌈log₂ k⌉`, counting both raw
input wires and all internal gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial Finset
open Cslib.Circuits
open Cslib.Circuits.Boolean (signature interpretation)
open Cslib.BitString (bitVal bitPoint)

variable {n o g k : ℕ}

/-- Run the repeated AND/OR pair on each input separately. -/
def flattenInputs (n t : ℕ) : Circuit signature n n :=
  Circuit.pi fun i : Fin n => (flattenWire t).comp (Circuit.wiring signature fun _ => i)

@[simp] theorem flattenInputs_size (n t : ℕ) : (flattenInputs n t).size = n * (2 * t) := by
  simp [flattenInputs]

@[simp] theorem flattenInputs_eval (t : ℕ) (x : Fin n → Bool) :
    (flattenInputs n t).eval interpretation x = x := by
  simp [flattenInputs]

theorem flattenInputs_lifted (R : Type*) [CommRing R] (t : ℕ) (x : Fin n → R) :
    (flattenInputs n t).eval (liftedGates R) x = fun i => flatten t (x i) := by
  simp only [flattenInputs, Circuit.eval_pi, Circuit.eval_comp, flattenWire_lifted,
    Circuit.eval_wiring, Function.comp_apply]

theorem flattenInputs_outputs_injective (n t : ℕ) :
    Function.Injective (flattenInputs n t).outputs := by
  intro i j h
  let x (l : Fin n) := decide (i = l)
  have he : (flattenInputs n t).eval interpretation x i =
      (flattenInputs n t).eval interpretation x j :=
    congrArg ((flattenInputs n t).program.trace interpretation x) h
  simpa [x] using he.symm

/-- Indices of positive-order Taylor coefficients strictly below order `k`. -/
abbrev TaylorIndex (n k : ℕ) :=
  (Fin n → Bool) × {m : Fin n →₀ ℕ // 0 < m.degree ∧ m.degree < k}

theorem finite_taylorIndex (n k : ℕ) : Finite (TaylorIndex n k) := by
  have h : {m : Fin n →₀ ℕ | 0 < m.degree ∧ m.degree < k}.Finite :=
    (Finsupp.finite_of_degree_lt k).subset fun _ hm => hm.2
  let _ := h.to_subtype
  exact inferInstanceAs (Finite ((Fin n → Bool) × ↥{m : Fin n →₀ ℕ | 0 < m.degree ∧ m.degree < k}))

/-- Each input or internal gate contributes one row. A column specifies a Boolean
point and a positive multi-index of degree below `k`. -/
def wireTaylorMatrix (R : Type*) [CommRing R] (k : ℕ) (c : Circuit signature n o) :
    Matrix (Wire n c.size) (TaylorIndex n k) R :=
  Matrix.of fun w j =>
    (shift (bitPoint j.1 : Fin n → R)
      (c.program.trace (liftedGates (MvPolynomial (Fin n) R)) X w)).coeff j.2.val

/-- Taking the Taylor expansion around `x` and reducing modulo all monomials of
degree at least `k` is a ring homomorphism. -/
def taylorClass (R : Type*) [CommRing R] (k : ℕ) (x : Fin n → Bool) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R ⧸ idealOfVars (Fin n) R ^ k :=
  (Ideal.Quotient.mk _).comp (shift (bitPoint x : Fin n → R)).toRingHom

variable (R : Type*) [CommRing R]

theorem taylorClass_flattenInputs {t : ℕ} (ht : k ≤ 2 ^ t) (x : Fin n → Bool) :
    taylorClass R k x ∘ (flattenInputs n t).eval (liftedGates (MvPolynomial (Fin n) R)) X =
      bitPoint x := by
  rw [flattenInputs_lifted]
  funext i
  have hi : IsIdempotentElem (eval (bitPoint x : Fin n → R) (X i)) := by
    rw [eval_X]
    exact bitVal_idempotent _ _
  have hmem := Ideal.pow_le_pow_right ht (shift_flatten_sub_mem_pow _ _ hi t)
  have he := Ideal.Quotient.eq.mpr hmem
  rw [eval_X] at he
  refine he.trans ?_
  cases hb : x i <;> simp [bitPoint, hb]

/-- After preprocessing, the truncated Taylor expansion of every wire of the
original program is precisely its constant Boolean value. -/
theorem taylorClass_trace {t : ℕ} (ht : k ≤ 2 ^ t) (p : Program signature n g)
    (x : Fin n → Bool) (w : Wire n g) :
    taylorClass R k x (p.trace (liftedGates (MvPolynomial (Fin n) R))
      ((flattenInputs n t).eval (liftedGates _) X) w) =
      Ideal.Quotient.mk (idealOfVars (Fin n) R ^ k)
        (C (bitVal R (p.trace interpretation x w))) := by
  let B := MvPolynomial (Fin n) R ⧸ idealOfVars (Fin n) R ^ k
  let v := (flattenInputs n t).eval (liftedGates (MvPolynomial (Fin n) R)) X
  calc
    _ = p.trace (liftedGates B) (taylorClass R k x ∘ v) w :=
      congrFun (p.map_trace (liftedHom (taylorClass R k x)) v) w
    _ = p.trace (liftedGates B) (bitPoint x) w := by
      rw [show taylorClass R k x ∘ v = bitPoint x from taylorClass_flattenInputs R ht x]
    _ = bitVal B (p.trace interpretation x w) :=
      (congrFun (p.map_trace (bitHom B) x) w).symm
    _ = _ := by cases p.trace interpretation x w <;> simp

/-- The rows attached to every original wire, including the preprocessed inputs,
are zero. -/
theorem wireTaylorMatrix_appended_eq_zero {t : ℕ} (ht : k ≤ 2 ^ t)
    (c : Circuit signature n o) (w : Wire n c.size) :
    (wireTaylorMatrix R k (c.comp (flattenInputs n t))).row
      (Program.appendedWire (flattenInputs n t).outputs w) = 0 := by
  funext j
  obtain ⟨x, m, hm, hlt⟩ := j
  have h := taylorClass_trace R ht c.program x w
  unfold taylorClass at h
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.eq] at h
  have hcoeff := (mem_pow_idealOfVars_iff' k _).mp h m hlt
  have hne : m ≠ 0 := fun he => hm.ne ((Finsupp.degree_eq_zero_iff m).mpr he).symm
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C, ite_eq_right hne, sub_zero] at hcoeff
  change (shift (bitPoint x : Fin n → R)
    (((flattenInputs n t).program.append (flattenInputs n t).outputs c.program).trace
      (liftedGates (MvPolynomial (Fin n) R)) X
      (Program.appendedWire (flattenInputs n t).outputs w))).coeff m = 0
  rw [Program.trace_append_appendedWire]
  exact hcoeff

/-- The only rows which may remain nonzero are the prefix wires which did not
become inputs of the original circuit. -/
def prefixRows (b : Circuit signature n n) (g : ℕ) : Finset (Wire n (b.size + g)) :=
  (univ \ univ.image b.outputs).image (Wire.castAdd g)

theorem prefixRows_card_le (b : Circuit signature n n) (g : ℕ)
    (hinj : Function.Injective b.outputs) : (prefixRows b g).card ≤ b.size := by
  apply card_image_le.trans
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj,
    card_univ, card_univ, Wire.card, Fintype.card_fin]
  omega

theorem appended_of_notMem_prefixRows (b : Circuit signature n n)
    {w : Wire n (b.size + g)} (hw : w ∉ prefixRows b g) :
    ∃ v : Wire n g, Program.appendedWire b.outputs v = w := by
  have h (a : Wire n b.size) (he : a.castAdd g = w) : ∃ i, b.outputs i = a := by
    by_contra hn
    apply hw
    exact mem_image.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ _, by simpa using hn⟩, he⟩
  cases w with
  | input i =>
    obtain ⟨j, hj⟩ := h (.input i) rfl
    exact ⟨.input j, by rw [Program.appendedWire_input, hj, Wire.castAdd_input]⟩
  | gate j =>
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨i, hi⟩ := h (.gate j) rfl
      exact ⟨.input i, by rw [Program.appendedWire_input, hi, Wire.castAdd_gate]⟩
    | right j => exact ⟨.gate j, rfl⟩

/-- **Rank obstruction.** There is an equivalent DAG with exactly two extra
gates per input per doubling of the Taylor order. The rank of the full matrix
of positive-order Taylor coefficients is at most the added gate count,
independently of the original DAG size. -/
theorem exists_low_wireTaylorRank [Nontrivial R] (k : ℕ) (c : Circuit signature n o) :
    ∃ d : Circuit signature n o, d.eval interpretation = c.eval interpretation ∧
      d.size = c.size + n * (2 * Nat.clog 2 k) ∧
      (wireTaylorMatrix R k d).rank ≤ n * (2 * Nat.clog 2 k) := by
  let _ := finite_taylorIndex n k
  let b := flattenInputs n (Nat.clog 2 k)
  refine ⟨c.comp b, funext fun x => by simp [b], by simp [b, Nat.add_comm], ?_⟩
  refine (Matrix.rank_le_card_of_support_subset _ (prefixRows b c.size) ?_).trans
    ((prefixRows_card_le b _ (flattenInputs_outputs_injective _ _)).trans_eq (flattenInputs_size _ _))
  rw [Function.support_subset_iff']
  intro w hw
  obtain ⟨v, rfl⟩ := appended_of_notMem_prefixRows b hw
  exact wireTaylorMatrix_appended_eq_zero R (Nat.le_pow_clog (by decide : 1 < 2) k) c v

end QGCT.BooleanSemantics
