module

public import QGCT.Quantum.SatNeighborSharing

/-!
# Classical preprocessing and coherent queries on actual SAT tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {b c d a z p m n L k : ℕ}

variable {I K : Type} {f : BitString n → K} {θ : BitString n → I}
    {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {e : BitString n → BitString L} {T : ℕ} {δ : ℝ}
abbrev Table (L : ℕ) := Prefix.sat.language.slice L

/-- One projection, chosen before the preprocessing circuit or the
quantum procedure. All outputs of shared gates and the single final
output may be supplied free to a separate bounded-error algorithm. -/
theorem sat_preprocessing (hl : 6740 ≤ L) :
    ∃ n, L ≤ 13000*n ∧ ∃ e : BitString n → BitString L, Projection e ∧
    (∀ x, Table L (e x) = parity n x) ∧
    ∀ (C : Circuit signature L 1) (B : (↥(roots C) → Bool) → BitAlgorithm L Z) (T : ℕ),
      Decides e (record C e (roots C)) B T (Table L) (1/3) →
      (max 0 ((L:ℝ) - 468000 * T)) ^ 2 ≤
        13000 ^ 2 * (reads C e * entropy (record C e (roots C))) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,hn,e,hp,he,?_⟩
  intro C B T h
  have hu := preprocessing hp h
  have hv : (n:ℝ) ≤ drift (fun x => Table L (e x)) := by
    rw [show (fun x => Table L (e x)) = parity n from funext he]
    exact parity_sensitivity _
  have hh : (L:ℝ) ≤ 13000*n := by exact_mod_cast hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_left _ _)
  refine max_le (mul_nonneg (by norm_num) (le_max_left _ _)) ?_
  exact le_trans (by linarith only [hv,hh]) (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (by norm_num))

/-- Pure count version for a hybrid with shared gates. No
correctness requirement applies to the preprocessing circuit itself. -/
theorem sat_count (hl : 6740 ≤ L) {C : Circuit signature L 1}
    {B : (↥(roots C) → Bool) → BitAlgorithm L Z}
    (h : Decides id (record C id (roots C)) B T (Table L) (1/3)) :
    (L - 468000*T)^2 ≤ 13000^2 * ((2*C.size+1) * ((shared C).card+1)) := by
  obtain ⟨n,_,e,hp,_,hk⟩ := sat_preprocessing (Z:=Z) hl
  have hc := hk C B T (fun x => h (e x))
  have hh := (entropy_le hp (C:=C) (roots C)).trans
    (Nat.cast_le.mpr (roots_card _))
  have hu := hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr (reads_bound _ _)) hh (entropy_nonneg _) (by positivity))
    (by positivity))
  by_cases he : 468000*T ≤ L
  · have ht : (468000:ℝ)*T ≤ L := by exact_mod_cast he
    rw [max_eq_right (sub_nonneg.mpr ht)] at hu
    have hw : (((L - 468000*T:ℕ):ℝ)) ^ 2 ≤
        ((13000^2 * ((2*C.size+1) * ((shared C).card+1)):ℕ):ℝ) := by
      rw [Nat.cast_sub he]
      push_cast at hu ⊢
      norm_num at hu ⊢
      exact hu
    exact_mod_cast hw
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge he)]
  simp

/-- For at least half the public dictionaries, the controller may be
designed after the full dictionary is known. The remaining row inputs
still obey the linear-query or quadratic preprocessing tradeoff. -/
theorem sat_dictionary (hl : 6740 ≤ L) :
    ∃ b, 0 < b ∧ L ≤ 13000*Count b ∧ 2^(Rows b) ≤ 2*(hard b).card ∧
    ∃ d : BitString (Span b) → BitString L, Projection d ∧ Specializes b d ∧
    ∀ f ∈ hard b, ∀ (C : Circuit signature L 1)
      (B : (↥(roots C) → Bool) → BitAlgorithm L Z) (T : ℕ),
      Decides (bind d f) (record C (bind d f) (roots C)) B T (Table L) (1/3) →
      (max 0 ((Count b:ℝ) / 2 - 36*T))^2 ≤
        reads C (bind d f) * entropy (record C (bind d f) (roots C)) := by
  obtain ⟨b,hb,h₀,h₁⟩ := scale hl
  obtain ⟨d,hp,hs⟩ := common_projection hb h₀
  refine ⟨b,hb,h₁,hard_many _,d,hp,hs,?_⟩
  intro f hf C B T h
  have hu := preprocessing (hp.bind f) h
  rw [show (fun x => Table L (bind d f x)) = lookupParity f from funext (hs f)] at hu
  refine le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (sub_le_sub ?_ le_rfl)) 2) hu
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact mem_hard.mp hf

end QGCT.Quantum.SatNeighbor
