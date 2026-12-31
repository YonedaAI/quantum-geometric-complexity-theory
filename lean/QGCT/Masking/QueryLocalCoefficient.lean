module

public import QGCT.Masking.QueryLocalPower

/-!
# Local arithmetic coefficients as feature products

No extraction of roots or per-table decoding is used. At odd return
the raw coefficient is the power attached to the row family. At
even return the only surviving datum is the number of rows.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField PowerSeries QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology Classical

namespace Coherent.PlaceGram

open Witness Fingerprint

variable {n q : ℕ}

def padded (f : BooleanFunction n) : Option (BitString n) → BooleanFunction n
  | none => zeroTable n
  | some a => translates f a

theorem padded_probe (f : BooleanFunction n) (S : Finset (BitString n)) :
    parityProbe (padded f) S = paddedProbe f S := by
  funext a
  cases a with
  | none => norm_num [parityProbe,QGCT.Langlands.Arithmetic.walsh,padded,paddedProbe,zeroTable,phaseSign]
  | some a => rfl

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : BooleanFunction n → ι → BooleanFunction n)

def raw (q : ℕ) : Data n q := fun f U =>
  -(coeff (degree P) (probeFactor h s (parityProbe (R f) U.val) P)).re

theorem ordinary (q : ℕ) : raw h s P (@translates n) q = Recovery.localData h s P n (2*q) := rfl

theorem anchored (q : ℕ) : raw h s P (@padded n) q =
    fun f U => -(first h s P n (2*q) f U).re := by
  funext f U
  rw [raw,padded_probe]
  rfl

theorem odd_return (ho : Odd (degree P / Nat.gcd H.index (degree P))) (q : ℕ) :
    Realizes R (Nat.gcd H.index (degree P)) (raw h s P R q) := by
  intro f U
  let u := parityProbe (R f) U.val
  rw [raw,probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    induce_trace_power (frob_generates K p m),Complex.neg_re,neg_neg]
  change ((((probeParameter h u (returnFrob K p m H ^ _)).val.trace) ^ _).re:ℂ) = _
  obtain ⟨j,hj⟩ := ho
  rw [map_pow,probeParameter_return,hj,pow_succ,pow_mul,phaseUnit_sq,one_pow,one_mul,phaseUnit_val]
  unfold u
  change _ = walshMoment (R f) univ U.val ^ Nat.gcd H.index (degree P)
  rw [← trace_parityProbe,Phase.trace_eq]
  norm_cast

theorem even_return (he : Even (degree P / Nat.gcd H.index (degree P))) (q : ℕ)
    (f : BooleanFunction n) (U : Recovery.Tests n (2*q)) :
    raw h s P R q f U = (Fintype.card ι:ℝ)^Nat.gcd H.index (degree P) := by
  let u := parityProbe (R f) U.val
  rw [raw,probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    induce_trace_power (frob_generates K p m),Complex.neg_re,neg_neg]
  change (((probeParameter h u (returnFrob K p m H ^ _)).val.trace) ^ _).re = _
  obtain ⟨j,hj⟩ := he
  rw [map_pow,probeParameter_return,hj,← two_mul,pow_mul,phaseUnit_sq,one_pow]
  simp
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re]

end Coherent.PlaceGram

end QGCT.Masking
