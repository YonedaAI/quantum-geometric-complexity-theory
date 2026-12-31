module

public import QGCT.Gap.ProfileRegular
public import QGCT.Gap.ProfileThreshold

/-!
# The threshold with an inverse-polynomial insertion allowance

The maximal normalized submodular price of one wire is rounded up to
a natural number. Impose a uniform upper bound of 1/(t+1) on the cost
of every profile-invisible insertion. The resulting rounded price is
polynomial precisely when the unrestricted batch size clipped at 2^d
is polynomial, provided t is polynomially bounded.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter QGCT.Moments

variable {n d b t s : ℕ} {f : BooleanFunction n} {D A : ℕ → ℕ}

def RegularBound (d t : ℕ) (f : BooleanFunction n) (s : ℕ) : Prop :=
  ∀ (b : ℕ) (p : SubmodPrice n b), Sensitive d t p → p.value {f} ≤ s*b

def regularSize (d t : ℕ) (f : BooleanFunction n) :=
  sInf {s | RegularBound d t f s}

theorem regular_bound (d t : ℕ) (f : BooleanFunction n) :
    RegularBound d t f (regularSize d t f) :=
  Nat.sInf_mem (s := {s | RegularBound d t f s})
    ⟨complexity interpretation (single f),fun _ p _ => p.circuit_bound f⟩

theorem regularSize_le (h : RegularBound d t f s) : regularSize d t f ≤ s :=
  Nat.sInf_le (s := {s | RegularBound d t f s}) h

theorem regularSize_batch (d t : ℕ) (f : BooleanFunction n) :
    regularSize d t f ≤ batchSize f := by
  apply regularSize_le
  intro b p _
  by_cases hb : 0 < b
  · have hh := (price_le_maximum p hb {f}).trans (Nat.le_ceil _)
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hb)).mp hh
  simpa [Nat.eq_zero_of_not_pos hb] using p.circuit_bound f

theorem regularSize_library (d t : ℕ) (f : BooleanFunction n) (hn : 0 < n) :
    regularSize d t f ≤ 2^d * libraryFactor n d + 1 := by
  apply regularSize_le
  intro b p h
  simpa only [libraryCost,librarySize,libraryFactor,Nat.mul_assoc] using h.ceiling f hn

theorem regularSize_lower (d t : ℕ) (f : BooleanFunction n) :
    min (batchSize f) (cutoff n d) ≤ regularSize d t f * multiplier n d t := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained {f}
  have hh := (regular_lower d t p {f}).trans
    (regular_bound d t f _ (regular d t p) (regular_sensitive d t p))
  rw [← Nat.mul_assoc] at hh
  rcases min_le_iff.mp hh with hu | hu
  · apply (min_le_left _ _).trans
    apply Nat.ceil_le.mpr
    rw [← hp,div_le_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast hu
  exact (min_le_right _ _).trans (Nat.le_of_mul_le_mul_right hu hb)

theorem multiplier_poly (D : ℕ → ℕ) (ha : PolynomiallyBounded A) :
    PolynomiallyBounded fun n => multiplier n (D n) (A n) :=
  (ha.add (PolynomiallyBounded.const 1)).mul
    ((voteCost_poly (PolynomiallyBounded.id.min D)).add (PolynomiallyBounded.const 1))

theorem regular_poly_iff (F : Functions) (D : ℕ → ℕ) (ha : PolynomiallyBounded A) :
    (PolynomiallyBounded fun n => regularSize (D n) (A n) (F n)) ↔
    (PolynomiallyBounded fun n => min (batchSize (F n)) (2^D n)) := by
  constructor
  · intro hp
    have hu := hp.mul (multiplier_poly D ha)
    have hb := (PolynomiallyBounded.const 2).mul
      ((hu.add PolynomiallyBounded.id).add (PolynomiallyBounded.const 1))
    apply hb.mono
    filter_upwards [hb.eventually_lt_two_pow] with n hh
    have hl := regularSize_lower (D n) (A n) (F n)
    have he : 2^min n (D n) = min (2^n) (2^D n) := by
      rcases le_total n (D n) with h | h
      · rw [min_eq_left h,min_eq_left (Nat.pow_le_pow_right (by decide) h)]
      rw [min_eq_right h,min_eq_right (Nat.pow_le_pow_right (by decide) h)]
    unfold cutoff at hl
    rw [he] at hl
    omega
  intro hp
  have hu := libraryFactor_poly (PolynomiallyBounded.id.min D)
  apply ((hp.mul (hu.add (PolynomiallyBounded.const 1))).add (PolynomiallyBounded.const 1)).mono
  filter_upwards [hp.eventually_lt_two_pow,eventually_ge_atTop 1] with n hh hn
  by_cases hs : batchSize (F n) ≤ 2^D n
  · rw [min_eq_left hs]
    exact (regularSize_batch _ _ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_add_right _ _))
  rw [min_eq_right (le_of_not_ge hs)] at hh ⊢
  have hd : D n ≤ n := by
    by_contra! h
    exact hh.not_ge (Nat.pow_le_pow_right (by decide) h.le)
  rw [min_eq_right hd]
  exact (regularSize_library _ _ _ hn).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)

theorem regular_superlog_iff (F : Functions) (hd : SuperPolynomial fun n => 2^D n)
    (ha : PolynomiallyBounded A) :
    (PolynomiallyBounded fun n => regularSize (D n) (A n) (F n)) ↔
    (PolynomiallyBounded fun n => batchSize (F n)) :=
  (regular_poly_iff F D ha).trans (poly_min_iff hd)

theorem regular_threshold (D : ℕ → ℕ) (ha : PolynomiallyBounded A) :
    SuperPolynomial (fun n => 2^D n) ↔
      ∀ F : Functions, (PolynomiallyBounded fun n => regularSize (D n) (A n) (F n)) →
        PolynomiallyBounded (fun n => batchSize (F n)) := by
  refine ⟨fun h F => (regular_superlog_iff F h ha).mp,?_⟩
  intro h
  apply (batch_threshold D).mpr
  intro F hp
  apply h F
  apply (regular_poly_iff F D ha).mpr
  exact ((profile_poly_iff F D).mp hp).mono_of_le
    (fun n => min_le_min_right _ (Nat.ceil_le.mpr (Voting.maximum_complexity (F n))))

theorem regular_criterion (F : Functions) (hd : SuperPolynomial fun n => 2^D n)
    (ha : PolynomiallyBounded A) :
    BatchObstruction F ↔ ¬ PolynomiallyBounded (fun n => regularSize (D n) (A n) (F n)) :=
  (batch_obstruction F).trans (regular_superlog_iff F hd ha).not.symm

end QGCT.Gap.Slices
