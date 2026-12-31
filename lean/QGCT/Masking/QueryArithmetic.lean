module

public import QGCT.Masking.QueryMoment

/-!
# A local determinant for a coherent parity experiment

One additional bit supplies a reference phase. The trace is nonnegative
and equals twice the summed acceptance probability. Thus every closed
point with odd return exponent records the exact data, including points
of even degree. At all remaining points every denominator is constant
as a function of the underlying table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

namespace Coherent

variable {n t : ℕ}

def anchor (f : BooleanFunction n) (S : Finset (BitString n)) (x : BitString n × Bool) :=
  x.2 && parityProbe (translates f) S x.1

def offset (f : BooleanFunction n) (S : Finset (BitString n)) : ℝ :=
  2^n + moment f (fun i => (S.equivFin.symm i).val)

theorem anchor_trace (f : BooleanFunction n) (S : Finset (BitString n)) :
    (Phase.matrix (anchor f S)).trace = (offset f S : ℂ) := by
  have he (a : BitString n) : ∑ b : Bool, phaseSign (anchor f S (a,b)) =
      1 + walsh (translates f a) S := by
    rw [Fintype.sum_bool,add_comm]
    simp [anchor]
    rfl
  change (Matrix.diagonal (fun i => phaseSign (anchor f S i))).trace = _
  rw [Matrix.trace_diagonal,Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [← show walshMoment (translates f) univ S = ∑ a, walsh (translates f a) S from rfl,
    translates_walsh]
  simp [offset,BitString]

theorem offset_readout {S : Finset (BitString n)} (hs : #S ≤ 2*t) :
    ∃ p : Plan n, ∀ f, offset f S = 2 * total f (initial p) (gates p) (project (p t)) t := by
  obtain ⟨p,hp⟩ := readout hs (fun i => (S.equivFin.symm i).val)
  exact ⟨p,fun f => (hp f).symm⟩

theorem offset_nonneg (f : BooleanFunction n) (S : Finset (BitString n)) :
    0 ≤ offset f S := by
  obtain ⟨p,hp⟩ := offset_readout (t := #S) (by omega : #S ≤ 2*#S)
  rw [hp,total]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (project_bound _ _).1)

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s z : CosetSection H) (P : Place K)

theorem anchor_coeff (f : BooleanFunction n) (S : Finset (BitString n))
    (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    coeff (degree P) (probeFactor h s (anchor f S) P) =
      -(offset f S : ℂ)^Nat.gcd H.index (degree P) := by
  rw [probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    induce_trace_power (frob_generates K p m)]
  change -((probeParameter h (anchor f S) (returnFrob K p m H ^ _)).val.trace) ^ _ = _
  obtain ⟨j,hj⟩ := hp
  rw [hj,map_pow,probeParameter_return,pow_succ,pow_mul,phaseUnit_sq,
    one_pow,one_mul,phaseUnit_val,anchor_trace]

theorem anchor_eq_iff (f g : BooleanFunction n) (S : Finset (BitString n))
    (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    probeFactor h s (anchor f S) P = probeFactor h z (anchor g S) P ↔
      walshMoment (translates f) univ S = walshMoment (translates g) univ S := by
  rw [probeFactor_eq_iff_coeff,anchor_coeff h s P _ _ hp,anchor_coeff h z P _ _ hp,
    neg_inj,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_injective.eq_iff,
    pow_left_inj₀ (offset_nonneg _ _) (offset_nonneg _ _)
      (Nat.gcd_pos_of_pos_right _ (degree_pos P)).ne',
    translates_walsh,translates_walsh,Complex.ofReal_injective.eq_iff,offset,offset,
    add_right_inj]

def PlaceMatch (f g : BooleanFunction n) (d : ℕ) :=
  ∀ S : Finset (BitString n), #S ≤ d →
    probeFactor h s (anchor f S) P = probeFactor h z (anchor g S) P

theorem place_iff (f g : BooleanFunction n) (d : ℕ)
    (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    PlaceMatch h s z P f g d ↔ Agreement f g d := by
  simp only [PlaceMatch,anchor_eq_iff h s z P _ _ _ hp]
  rw [agreement_iff_markedMatch,← walshAgreement_iff_markedMatch]

theorem same_iff_place (f g : BooleanFunction n) (t : ℕ)
    (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    Same f g t ↔ PlaceMatch h s z P f g (2*t) := by
  rw [place_iff h s z P _ _ _ hp,same_iff]

theorem same_iff_frob (f g : BooleanFunction n) (t : ℕ) :
    Same f g t ↔ ∀ S : Finset (BitString n), #S ≤ 2*t →
      SimultaneousFrob h s (translates f) (translates g) S := by
  rw [same_iff,agreement_iff_simultaneous h s]

theorem place_blind (f g : BooleanFunction n) (d : ℕ)
    (hp : Even (degree P / Nat.gcd H.index (degree P))) :
    PlaceMatch h s z P f g d :=
  fun _ _ => (probeFactor_eq_iff _ _ _ _ _ _).mpr (Or.inl hp)

end Coherent

end QGCT.Masking
