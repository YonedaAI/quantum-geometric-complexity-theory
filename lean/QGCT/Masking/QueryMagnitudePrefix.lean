module

public import QGCT.Masking.QueryMagnitudePlaces

/-!
# Exact preservation criterion for the original unpadded coefficients

The observed coefficient uses a distinct-address parity probe, one
closed place and all marked subsets through the requested budget.
The place may vary with the width. At every sufficiently large
width its return exponent must be odd, and the budget must grow at
least as the width divided by its logarithm.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Filter Asymptotics
open scoped Classical

namespace Coherent.Magnitude

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (P : ℕ → Place K) (r : ℕ → ℕ)

def raw : Tests := fun n f g =>
  Recovery.localData h s (P n) n (r n) f = Recovery.localData h t (P n) n (r n) g

def enough (H : Subgroup (Gal(Extension K p m / K))) (P : ℕ → Place K) (r : ℕ → ℕ) :=
  (∀ᶠ n in atTop, Odd (degree (P n) / Nat.gcd H.index (degree (P n)))) ∧
  (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (r n:ℝ))

theorem raw_measures :
    Measures (interval r (fun n => active H (P n))) (raw h s t P r) := by
  constructor
  · intro n f g hs
    unfold raw
    funext S
    by_cases ho : active H (P n)
    · rw [Recovery.localData_eq h s ho,Recovery.localData_eq h t ho,Recovery.distinct,
        Recovery.distinct,hs _ ⟨S.property,ho⟩]
    have he := (probeFactor_eq_iff h s t (parityProbe (translates f) S.val)
      (parityProbe (translates g) S.val) (P n)).mpr (Or.inl (Nat.not_odd_iff_even.mp ho))
    rw [Recovery.localData,Recovery.localData,he]
  intro n f g he d hd xs
  obtain ⟨S,hS⟩ := Recovery.through_distinct (n := n) (ℓ := r n)
    ⟨⟨d,Nat.lt_succ_of_le hd.1⟩,xs⟩
  have hv := congrFun he S
  rw [Recovery.localData_eq h s hd.2,Recovery.localData_eq h t hd.2] at hv
  have hi (u : BooleanFunction n) : moment u xs = Recovery.distinct n (r n) u S := hS u
  rw [hi,hi]
  apply (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _)
    (Nat.gcd_pos_of_pos_right H.index (degree_pos (P n))).ne').mp
  rw [← abs_pow,← abs_pow,hv]

theorem raw_iff :
    (Preserves (raw h s t P r) size ↔ enough H P r) ∧
    (Preserves (raw h s t P r) batchSize ↔ enough H P r) := by
  have hh := (raw_measures h s t P r).classifies
  rwa [interval_iff] at hh

theorem fixed (Q : Place K) :
    let cond := Odd (degree Q / Nat.gcd H.index (degree Q)) ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (r n:ℝ))
    (Preserves (raw h s t (fun _ => Q) r) size ↔ cond) ∧
    (Preserves (raw h s t (fun _ => Q) r) batchSize ↔ cond) := by
  simpa only [enough,Filter.eventually_const] using raw_iff h s t (fun _ => Q) r

end Coherent.Magnitude

end QGCT.Masking
