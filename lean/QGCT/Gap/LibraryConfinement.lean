module

public import QGCT.Gap.LibraryRate
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# A universal library for all low-price batch targets

The same set U works for every target pool of price at most t,
and every required accuracy is allowed. The exponent in the size
bound is polynomial in n, t and the inverse relative error.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

def threshold (k t : ℕ) := (k+1)*(t+1)
def bits (n k t : ℕ) := Voting.classExponent n (threshold k t)

theorem bits_poly {K T : ℕ → ℕ} (hk : PolynomiallyBounded K) (ht : PolynomiallyBounded T) :
    PolynomiallyBounded (fun n => bits n (K n) (T n)) := by
  unfold bits
  apply Voting.classExponent_poly
  unfold threshold
  fun_prop

theorem margin (k : ℕ) (hp : maximumPrice T ≤ t) :
    ((k+1:ℕ):ℝ)*maximumPrice T < threshold k t := by
  unfold threshold
  rw [Nat.cast_mul,Nat.cast_succ t]
  exact mul_lt_mul_of_pos_left (hp.trans_lt (lt_add_one _)) (by positivity)

structure Confines (U : Pool n) (k t : ℕ) extends Ready U (threshold k t) where
  card : Nat.card U ≤ 2^bits n k t

theorem universal (n k t : ℕ) : ∃ U : Pool n, Nonempty (Confines U k t) := by
  obtain ⟨U,⟨h⟩,hc⟩ := small_ready n (show 0 < threshold k t by unfold threshold; positivity)
  exact ⟨U,⟨⟨h,hc⟩⟩⟩

theorem Confines.cover (h : Confines U k t) (hp : maximumPrice T ≤ t) : T ⊆ U :=
  h.contains (below (margin k hp))

theorem Confines.rate (h : Confines U k t) (hp : maximumPrice T ≤ t) :
    maximumPrice T ≤ Batch.rate (allowed U) ∅ T ∧
      (k:ℝ)*Batch.rate (allowed U) ∅ T ≤ ((k+1:ℕ):ℝ)*maximumPrice T :=
  ⟨h.toReady.lower (h.cover hp),h.toReady.upper (margin k hp)⟩

theorem Confines.auxiliary (h : Confines U k t) (hp : maximumPrice T ≤ t) :
    ∃ (Z : Multiset (Pool n)) (N c : ℕ), Inside U Z ∧ 0 < N ∧
      Run (allowed U) (Z + N • {∅}) (Z + N • {T}) c ∧
      N*maximumPrice T ≤ c ∧ (k:ℝ)*c ≤ N*((k+1:ℕ):ℝ)*maximumPrice T := by
  obtain ⟨Z,N,c,hz,hn,hr,he⟩ := h.certified (h.cover hp)
  obtain ⟨h₁,h₂⟩ := h.rate hp
  refine ⟨Z,N,c,hz,hn,hr,?_,?_⟩
  · rw [he]
    exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  rw [he,mul_left_comm, mul_assoc (N:ℝ)]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)

theorem Confines.batches (h : Confines U k t) (hp : maximumPrice T ≤ t) :
    ∃ C : ℕ, ∀ N, ∃ c, Run (allowed U) (N • {∅}) (N • {T}) c ∧
      batchCost T N ≤ c ∧ (k:ℝ)*c ≤ N*((k+1:ℕ):ℝ)*maximumPrice T + k*(C:ℝ) := by
  obtain ⟨C,hC⟩ := h.overhead (h.cover hp)
  refine ⟨C,fun N => ?_⟩
  have hr := h.cost_spec (h.cover hp) N
  refine ⟨_,hr,batchCost_le (produces_iff.mpr (genuine hr)),?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (h.rate hp).2 (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_left (hC N) (Nat.cast_nonneg k)
  linarith only [h₁,h₂]

theorem confinement (n k t : ℕ) :
    ∃ U : Pool n, Nat.card U ≤ 2^bits n k t ∧ ∀ T : Pool n, maximumPrice T ≤ t →
      T ⊆ U ∧ maximumPrice T ≤ rate (allowed U) ∅ T ∧
        (k:ℝ)*rate (allowed U) ∅ T ≤ ((k+1:ℕ):ℝ)*maximumPrice T := by
  obtain ⟨U,⟨h⟩⟩ := universal n k t
  exact ⟨U,h.card,fun _ hp => ⟨h.cover hp,h.rate hp⟩⟩

end QGCT.Gap.Library
