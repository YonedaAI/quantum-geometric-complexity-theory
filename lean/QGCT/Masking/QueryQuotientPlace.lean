module

public import QGCT.Masking.QueryQuotientThreshold
public import QGCT.Masking.QueryCyclePlace

/-!
# The quotient threshold at a finite-field place

This comparison uses the coefficient at the degree of the place in
the actual first local denominator factor of the tensor induction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (P : Place K) (D : ℕ → ℕ)
    {α b : ℝ}

theorem observation_eq (U : ℕ → Set ℕ) (c : ℕ) (b : ℝ) :
    observation id U c b = Cycles.Normalized U c b := by
  funext n f g
  simp only [observation,Reads,Near,discrepancy,Cycles.Normalized,id_eq]

theorem place (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hd : PolynomiallyBounded D) (r : ℕ) :
    let c := Nat.gcd H.index (degree P)
    let ok := Odd (degree P/c) ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (D n:ℝ)) ∧
      2 ≤ b ∧ ((2:ℝ)^α)^(c+1) ≤ b^2
    let data := Cycles.measured h s t P D b
    (Preserves size (width α) id r data ↔ ok) ∧
      (Preserves batchSize (width α) id r data ↔ ok) := by
  have hu : Cycles.Envelope (Magnitude.interval D (fun _ => Magnitude.active H P)) :=
    ⟨D,hd,Eventually.of_forall fun _ _ hm => hm.1⟩
  rw [Cycles.measured_eq h s t P D hb,← observation_eq]
  simpa only [Magnitude.interval_iff,Magnitude.active,Filter.eventually_const,and_assoc] using
    classify (Nat.gcd_pos_of_pos_right H.index (degree_pos P)) ha hl hb hu r

theorem half (hu : Magnitude.Enough (fun n => {d | d ≤ D n})) (r : ℕ) :
    Both (width (1/2)) id r
      (Cycles.Normalized (fun n => {d | d ≤ D n}) 3 2) := by
  rw [← observation_eq]
  apply adequate (by decide) (by norm_num) (by norm_num) _ r
  refine ⟨hu,le_rfl,?_⟩
  rw [rate,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  norm_num

end Coherent.Quotients

end QGCT.Masking
