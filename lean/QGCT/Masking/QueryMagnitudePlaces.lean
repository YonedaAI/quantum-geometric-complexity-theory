module

public import QGCT.Masking.QueryMagnitudeOrder

/-!
# Schedules of unpadded local parity denominators

At each width and each tensor order use any set of closed places.
The measured orders are those for which at least one place has odd
return exponent. Nothing requires the degree itself to be odd.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField PowerSeries
open scoped Classical PowerSeries.WithPiTopology

namespace Coherent.Magnitude

variable {n d : ℕ} {f g : BooleanFunction n}

def tuple (f : BooleanFunction n) (xs : Fin d → BitString n) :=
  parityProbe (fun a i => translates f a (xs i)) univ

theorem tuple_trace (f : BooleanFunction n) (xs : Fin d → BitString n) :
    (Phase.matrix (tuple f xs)).trace = (moment f xs:ℂ) := by
  rw [tuple,trace_parityProbe,walshMoment,moment,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [QGCT.Langlands.Arithmetic.walsh,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  cases he : f (shift a (xs i)) <;> simp [translates,he,phaseSign,sign]

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

def active (H : Subgroup (Gal(Extension K p m / K))) (P : Place K) :=
  Odd (degree P / Nat.gcd H.index (degree P))

theorem coefficient {P : Place K} (ho : active H P)
    (f : BooleanFunction n) (xs : Fin d → BitString n) :
    coeff (degree P) (probeFactor h s (tuple f xs) P) =
      -(moment f xs:ℂ)^Nat.gcd H.index (degree P) := by
  rw [probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    induce_trace_power (frob_generates K p m)]
  change -((probeParameter h (tuple f xs) (returnFrob K p m H ^
    (degree P / Nat.gcd H.index (degree P)))).val.trace)^_ = _
  obtain ⟨j,hj⟩ := ho
  rw [hj,map_pow,probeParameter_return,pow_succ,pow_mul,phaseUnit_sq,one_pow,one_mul,
    phaseUnit_val,tuple_trace]

theorem reads (P : Place K) (xs : Fin d → BitString n) :
    probeFactor h s (tuple f xs) P = probeFactor h t (tuple g xs) P ↔
      (active H P → moment f xs ^ Nat.gcd H.index (degree P) =
        moment g xs ^ Nat.gcd H.index (degree P)) := by
  by_cases ho : active H P
  · rw [probeFactor_eq_iff_coeff,coefficient h s ho,coefficient h t ho,neg_inj,
      ← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_injective.eq_iff,
      iff_true_intro ho,true_implies]
  exact iff_of_true ((probeFactor_eq_iff ..).mpr (Or.inl (Nat.not_odd_iff_even.mp ho)))
    fun he => (ho he).elim

def uses (H : Subgroup (Gal(Extension K p m / K))) (W : ℕ → ℕ → Set (Place K)) (n : ℕ) :=
  {d | ∃ P ∈ W n d, active H P}

def agreesAt (W : ℕ → ℕ → Set (Place K)) : Tests :=
  fun n f g => ∀ (d : ℕ) (P : Place K), P ∈ W n d → ∀ xs : Fin d → BitString n,
    probeFactor h s (tuple f xs) P = probeFactor h t (tuple g xs) P

theorem measures (W : ℕ → ℕ → Set (Place K)) :
    Measures (uses H W) (agreesAt h s t W) := by
  constructor
  · intro n f g hs d P hp xs
    rw [reads]
    exact fun ho => congrArg (·^_) (hs d ⟨P,hp,ho⟩ xs)
  intro n f g he d hd xs
  obtain ⟨P,hp,ho⟩ := hd
  have hh := (reads h s t P xs).mp (he d P hp xs) ho
  apply (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _)
    (Nat.gcd_pos_of_pos_right H.index (degree_pos P)).ne').mp
  rw [← abs_pow,← abs_pow,hh]

theorem places (W : ℕ → ℕ → Set (Place K)) :
    (Preserves (agreesAt h s t W) size ↔ Enough (uses H W)) ∧
    (Preserves (agreesAt h s t W) batchSize ↔ Enough (uses H W)) :=
  (measures h s t W).classifies

end Coherent.Magnitude

end QGCT.Masking
