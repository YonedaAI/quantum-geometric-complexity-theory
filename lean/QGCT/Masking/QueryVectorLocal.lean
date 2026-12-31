module

public import QGCT.Masking.QueryVectorSupport

/-!
# Local determinant coefficients for jointly supported Boolean tests
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix
open scoped PowerSeries.WithPiTopology

variable {I : Type*} {c : ℕ} {F G : BitString n → BitString j}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H)

open PowerSeries

variable (R : Reader I n j c) (F G : BitString n → BitString j)
    {S : Finset (BitString n)} {test : (I → Bool) → Bool}

theorem Reader.trace (test : (I → Bool) → Bool) :
    (Phase.matrix (test ∘ R.row F)).trace = (R.observed F (sign ∘ test):ℂ) := by
  rw [Phase.matrix,Matrix.trace_diagonal,Reader.observed,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  cases he : test (R.row F a) <;> simp [sign,he]

theorem Reader.local_coeff {P : Place K} (ho : Magnitude.active H P) (test : (I → Bool) → Bool) :
    coeff (degree P) (probeFactor h s (test ∘ R.row F) P) =
      -(R.observed F (sign ∘ test):ℂ)^Nat.gcd H.index (degree P) := by
  rw [probeFactor,coeff_inverseFactor_degree _ (degree_pos P).ne',induce_local_trace,
    probeParameter_return]
  obtain ⟨i,hi⟩ := ho
  rw [hi,pow_succ,pow_mul,phaseUnit_sq,one_pow,one_mul,phaseUnit_val,R.trace]

theorem Reader.local_bound (P : Place K) (ht : R.Supports S test) :
    let d := Nat.gcd H.index (degree P)
    ‖coeff (degree P) (probeFactor h s (test ∘ R.row F) P) -
      coeff (degree P) (probeFactor h u (test ∘ R.row G) P)‖ / ((2^n)^c)^d ≤
      2*c*(#S:ℝ)*d*edits F G/2^n := by
  intro d
  by_cases ho : Magnitude.active H P
  · rw [R.local_coeff h s F ho,R.local_coeff h u G ho,neg_sub_neg,
      ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm]
    exact R.power_bound F G ht d
  have hh := (probeFactor_eq_iff h s u (test ∘ R.row F) (test ∘ R.row G) P).mpr
    (Or.inl (Nat.not_odd_iff_even.mp ho))
  rw [hh,sub_self,norm_zero,zero_div]
  positivity

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
