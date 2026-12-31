module

public import QGCT.Masking.DistinctDegree
public import QGCT.Masking.Joint

/-!
# Degree of arithmetic recovery from marked parity probes

Normalize the first real Euler coefficient by the base cardinality.
When the marks are translated inputs, these coordinates have the
same optimal recovery degree as the full tensors. The first possible
local coefficient gives the same threshold at every odd place of
degree coprime to the subgroup index. For larger greatest common
divisors there is a power-dependent lower bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField PowerSeries QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

namespace Recovery

variable {n ℓ d t : ℕ}
variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

/-- Normalized first coefficients of tensor-induced Euler products. -/
def globalData (n ℓ : ℕ) (f : BooleanFunction n) (S : Tests n ℓ) : ℝ :=
  (coeff 1 (∏' P : Place K, (probeFactor h s (parityProbe (translates f) S.val) P)⁻¹)).re /
    Nat.card K

theorem globalData_eq (n ℓ : ℕ) : globalData h s n ℓ = distinct n ℓ := by
  funext f S
  rw [globalData,probe_euler_product,← wireL,coeff_one_wireL,translates_walsh]
  simp [distinct]
  rfl

theorem global_exact_iff (ho : Odd t) (ht : t ≤ 2^n) :
    Exact (globalData h s n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d := by
  rw [globalData_eq,distinct_exact_iff ho ht]

theorem global_sign_iff (ho : Odd t) (ht : t ≤ 2^n) :
    StrictSign (globalData h s n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d := by
  rw [globalData_eq,distinct_sign_iff ho ht]

/-- Negative real part of the first possible nonconstant coefficient
of each local denominator. -/
def localData (P : Place K) (n ℓ : ℕ) (f : BooleanFunction n) (S : Tests n ℓ) : ℝ :=
  -(coeff (degree P) (probeFactor h s (parityProbe (translates f) S.val) P)).re

theorem localData_eq {P : Place K} (hp : Odd (degree P / Nat.gcd H.index (degree P)))
    (f : BooleanFunction n) (S : Tests n ℓ) :
    localData h s P n ℓ f S = distinct n ℓ f S ^ Nat.gcd H.index (degree P) := by
  let u := parityProbe (translates f) S.val
  rw [localData,probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    induce_trace_power (frob_generates K p m),Complex.neg_re,neg_neg]
  change (((probeParameter h u (returnFrob K p m H ^ _)).val.trace) ^ _).re = _
  obtain ⟨j,hj⟩ := hp
  rw [map_pow,probeParameter_return,hj,pow_succ,pow_mul,phaseUnit_sq,one_pow,one_mul,phaseUnit_val]
  unfold u
  rw [trace_parityProbe,translates_walsh,← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

theorem localData_coprime {P : Place K} (hp : Odd (degree P))
    (hc : Nat.Coprime H.index (degree P)) (n ℓ : ℕ) :
    localData h s P n ℓ = distinct n ℓ := by
  funext f S
  rw [localData_eq h s (by rwa [hc.gcd_eq_one,Nat.div_one]),hc.gcd_eq_one,pow_one]

theorem local_exact_iff {P : Place K} (hp : Odd (degree P)) (hc : Nat.Coprime H.index (degree P))
    (ho : Odd t) (ht : t ≤ 2^n) :
    Exact (localData h s P n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d := by
  rw [localData_coprime h s hp hc,distinct_exact_iff ho ht]

theorem local_sign_iff {P : Place K} (hp : Odd (degree P)) (hc : Nat.Coprime H.index (degree P))
    (ho : Odd t) (ht : t ≤ 2^n) :
    StrictSign (localData h s P n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d := by
  rw [localData_coprime h s hp hc,distinct_sign_iff ho ht]

theorem local_lower {P : Place K} (hp : Odd (degree P / Nat.gcd H.index (degree P)))
    (ho : Odd t) (ht : t ≤ 2^n) (hl : StrictSign (localData h s P n ℓ) t d) :
    min t (2^n-t) / 2 ≤ ℓ/2 * (Nat.gcd H.index (degree P) * d) := by
  let e := Nat.gcd H.index (degree P)
  let Q (i : Tests n ℓ) := (MvPolynomial.X i : MvPolynomial (Tests n ℓ) ℝ)^e
  have hq (i : Tests n ℓ) : (Q i).totalDegree ≤ e := (MvPolynomial.totalDegree_X_pow i _).le
  apply (distinct_sign_iff ho ht).mp
  intro x
  obtain ⟨R,hr,he⟩ := hl x
  refine ⟨R.eval₂ MvPolynomial.C Q,
    (substitution_degree _ _ hq).trans (Nat.mul_le_mul_left _ hr),?_⟩
  intro f hf
  have hv : MvPolynomial.eval (distinct n ℓ f) ∘ Q = localData h s P n ℓ f := by
    funext i
    simp [Q,e,localData_eq h s hp]
  rw [← MvPolynomial.eval_assoc,hv]
  exact he _ hf

end Recovery

end QGCT.Masking
