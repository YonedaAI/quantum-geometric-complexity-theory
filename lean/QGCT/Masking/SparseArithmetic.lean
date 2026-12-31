module

public import QGCT.Masking.SparseSeparator
public import QGCT.Masking.Joint

/-!
# Stability and separation for sparse arithmetic measurements

The same probes can be read from first coefficients of the global
series. At a single odd-degree closed point the local coefficient is
the negative of an odd power of the unnormalized pair measurement.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField PowerSeries QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Moments QGCT.Batch

variable {n : ℕ} {f g : BooleanFunction n}

theorem pair_walsh (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n) :
    walshMoment (translates f) univ {origin n,v} = (pairMeasurement f v : ℂ) := by
  have hs (b : Bool) : phaseSign b = (sign b : ℂ) := by cases b <;> simp [phaseSign,sign]
  simp [walshMoment,walsh,translates,pairMeasurement,moment,Fin.prod_univ_two,hs,Ne.symm hv]

theorem odd_amplify {j : ℕ} (hj : Odd j) {x y : ℝ} (h : y + 8 ≤ x) :
    y^j + 2*4^j ≤ x^j := by
  have hn : j ≠ 0 := by obtain ⟨i,hi⟩ := hj; omega
  have hd : 2 * (4:ℝ)^j ≤ 8^j := by
    simpa [two_mul,show (4:ℝ) + 4 = 8 by norm_num] using pow_add_pow_le (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 4) hn
  have hp (a b : ℝ) (ha : 0 ≤ a) (hab : a + 8 ≤ b) : a^j + 2*4^j ≤ b^j :=
    le_trans (add_le_add_right hd _) ((pow_add_pow_le ha (by norm_num : (0:ℝ) ≤ 8) hn).trans
      (hj.strictMono_pow.monotone hab))
  rcases le_total 0 y with hy|hy
  · exact hp _ _ hy h
  rcases le_total x 0 with hx|hx
  · have he := hp (-x) (-y) (by linarith) (by linarith)
    rw [hj.neg_pow,hj.neg_pow] at he
    linarith only [he]
  have he := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8)
    (show 8 ≤ x + -y by linarith) j).trans (add_pow_le hx (neg_nonneg.mpr hy) j)
  rw [hj.neg_pow] at he
  have h8 : (8:ℝ)^j = 2^(j-1) * (2*4^j) := by
    rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),← mul_pow]
    norm_num
  rw [h8] at he
  linarith only [le_of_mul_le_mul_left he (by positivity)]

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem pair_coeff (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n) :
    coeff 1 (wireL h s (translates f) {origin n,v}) =
      (Nat.card K : ℂ) * (pairMeasurement f v : ℂ) := by
  rw [coeff_one_wireL,pair_walsh _ hv]

def arithmeticVector (f g : BooleanFunction n) (v : pairQueries f) : ℝ :=
  (coeff 1 (wireL h s (translates g) {origin n,v.val})).re / Nat.card K

theorem arithmeticVector_eq (f g : BooleanFunction n) :
    arithmeticVector h s f g = queryVector f g := by
  funext v
  rw [arithmeticVector,pair_coeff h s _ (query_ne_origin v.property),queryVector]
  simp

/-- The separating polynomial can be applied directly to normalized
first coefficients of the sparse arithmetic measurements. -/
theorem arithmetic_separator (ho : Odd (Phase.count f)) :
    MvPolynomial.eval (arithmeticVector h s f f) (orbitPolynomial f) = 1 ∧
      ∀ g : BooleanFunction n, Phase.count g = Phase.count f →
        size g + n < size f ∨ maximumPrice {g} + n < maximumPrice {f} →
          MvPolynomial.eval (arithmeticVector h t f g) (orbitPolynomial f) = 0 := by
  simp only [arithmeticVector_eq,orbitPolynomial_self,true_and]
  intro g hw hc
  exact orbitPolynomial_zero ho hw.symm fun ht => hc.elim ht.size_le.not_gt ht.price_le.not_gt

theorem local_pair_coeff (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n)
    {P : Place K} (hp : Odd (degree P)) :
    coeff (degree P) (probeFactor h s (parityProbe (translates f) {origin n,v}) P) =
      -(pairMeasurement f v : ℂ) ^ Nat.gcd H.index (degree P) := by
  let u := parityProbe (translates f) {origin n,v}
  rw [probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    induce_trace_power (frob_generates K p m)]
  change -((probeParameter h u (returnFrob K p m H ^ _)).val.trace) ^ _ = _
  have ho := hp.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right H.index (degree P)))
  obtain ⟨j,hj⟩ := ho
  rw [map_pow,probeParameter_return,hj,pow_succ,pow_mul,phaseUnit_sq,one_pow,one_mul,phaseUnit_val]
  unfold u
  rw [trace_parityProbe,pair_walsh _ hv]

def localPair (f : BooleanFunction n) (P : Place K) (v : BitString n) : ℝ :=
  (coeff (degree P) (probeFactor h s (parityProbe (translates f) {origin n,v}) P)).re

theorem localPair_eq (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n)
    {P : Place K} (hp : Odd (degree P)) :
    localPair h s f P v = -(pairMeasurement f v) ^ Nat.gcd H.index (degree P) := by
  rw [localPair,local_pair_coeff h s _ hv hp,← Complex.ofReal_pow]
  rw [Complex.neg_re,Complex.ofReal_re]

theorem local_pair_gap (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g)
    {P : Place K} (hp : Odd (degree P)) (hn : ¬ IsTranslate f g) :
    ∃ v ∈ pairQueries f, localPair h s f P v + 2*4^Nat.gcd H.index (degree P) ≤
      localPair h t g P v := by
  have he : ¬ ClosePairs f g := mt (sparse_translation_iff ho hw).mp hn
  unfold ClosePairs at he
  push Not at he
  obtain ⟨v,hv,hl⟩ := he
  refine ⟨v,hv,?_⟩
  rw [localPair_eq h s _ (query_ne_origin hv) hp,localPair_eq h t _ (query_ne_origin hv) hp]
  linarith only [odd_amplify (hp.of_dvd_nat (Nat.gcd_dvd_right H.index _)) hl]

theorem local_pair_stability (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g)
    {P : Place K} (hp : Odd (degree P)) (A : BitString n → ℝ)
    (he : ∀ v ∈ pairQueries f,
      |A v - localPair h s f P v| < 4^Nat.gcd H.index (degree P) ∧
      |A v - localPair h t g P v| < 4^Nat.gcd H.index (degree P)) :
    IsTranslate f g := by
  by_contra hn
  obtain ⟨v,hv,hl⟩ := local_pair_gap h s t ho hw hp hn
  obtain ⟨hf,hg⟩ := he v hv
  linarith only [hl,(abs_lt.mp hf).2,(abs_lt.mp hg).1]

theorem local_pair_radius_sharp {P : Place K} (hp : Odd (degree P)) :
    ∃ (f g : BooleanFunction 3), Phase.count f = 3 ∧ Phase.count g = 3 ∧
      ¬ IsTranslate f g ∧ ∀ v ≠ origin 3,
        |localPair h s f P v| = 4^Nat.gcd H.index (degree P) ∧
        |localPair h t g P v| = 4^Nat.gcd H.index (degree P) := by
  obtain ⟨f,g,_,hf,hg,hn,_⟩ := sparse_radius_sharp
  have he (u : BooleanFunction 3) (hu : Phase.count u = 3) (r : CosetSection H)
      (v : BitString 3) (hv : v ≠ origin 3) :
      |localPair h r u P v| = 4^Nat.gcd H.index (degree P) := by
    rw [localPair_eq h r _ hv hp,abs_neg,abs_pow,pairMeasurement_eq,hu]
    obtain ⟨i,hi⟩ := pairCount_even u hv
    have hl := pairCount_le u v
    rcases (show pairCount u v = 0 ∨ pairCount u v = 2 by omega) with h|h <;> norm_num [h]
  exact ⟨f,g,hf,hg,hn,fun v hv => ⟨he f hf s v hv,he g hg t v hv⟩⟩

/-- Different queried pairs may have different conjugating matrices.
Matching just these pairs forces a single translation for the full table. -/
theorem sparse_frob_iff (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g) :
    (∀ v ∈ pairQueries f, SimultaneousFrob h s (translates f) (translates g) {origin n,v}) ↔
      IsTranslate f g := by
  constructor
  · intro he
    apply (sparse_translation_iff ho hw).mp
    intro v hv
    have hh := (wireL_eq_iff_moment h s s _ _ _).mp
      (SimultaneousFrob.wireL_eq h s (he v hv))
    rw [pair_walsh _ (query_ne_origin hv),pair_walsh _ (query_ne_origin hv),
      Complex.ofReal_injective.eq_iff] at hh
    rw [hh]
    linarith
  intro ht v hv
  apply (agreement_iff_simultaneous h s f g 2).mp (ht.sample 2).agreement
  simp [Ne.symm (query_ne_origin hv)]

end QGCT.Masking
