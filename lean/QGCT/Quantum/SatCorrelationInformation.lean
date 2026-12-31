module

public import QGCT.Quantum.SatCorrelationVariation

/-!
# Control information and hidden parity despite full drift
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {r : ℕ}
open Real (log log_pow log_pos log_le_log)

lemma entropy_from_levels {I : Type} {θ : BitString n → I} {s : ℕ}
    (h : ∀ x, (level θ univ x).card ≤ 2^s) : (n:ℝ) - s ≤ entropy θ := by
  have hl (x) : log (level θ univ x).card ≤ (s:ℝ)*log 2 := by
    have hp : (0:ℝ) < (level θ univ x).card := by
      exact_mod_cast level_pos θ (mem_univ x)
    have ht : ((level θ univ x).card:ℝ) ≤ 2^s := by exact_mod_cast h x
    exact (log_le_log hp ht).trans_eq (log_pow _ _)
  have hs := sum_le_sum (s:=univ) (fun x _ => hl x)
  rw [sum_const,card_univ,SatTrace.words,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hs
  rw [entropy,info,card_univ,SatTrace.words,Nat.cast_pow,Nat.cast_ofNat,log_pow,
    le_div_iff₀ (by positivity : (0:ℝ) < 2^n),
    le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [hs]

namespace Layout

variable (π : Layout n k r)

theorem entropy_large (b : Bool) : (n:ℝ) - 3*k ≤ entropy (π.view b) := by
  simpa using entropy_from_levels (π.small_fiber b)

theorem hard : Hidden (π.view false) (parity n) (fun _ => 1) (2*k) := by
  apply hidden_of_missed
  intro S hS h
  have ht := (π.packing false).hit π.hidden h
  have hk : 2*k ≤ S.card := by
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,mul_one] at ht
    rw [Nat.mul_comm]
    exact_mod_cast ht
  omega

theorem hard_bits (hp : Projection e) {g : BooleanFunction L} (he : ∀ x, g (e x) = parity n x)
    {Z : Type*} [Fintype Z] {B : Record k r → BitAlgorithm L Z}
    (h : Decides e (π.view false) B T g (1/3)) : k ≤ T := by
  have ht := projection_required hp (controlled_public B (π.view false)) (fun _ _ => rfl)
    π.hard (controlled_decides h he)
  omega

theorem hidden_average {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} {b : Budget}
    (hb : Covers D (π.view false) b T) (hd : b.total T < 2*k) :
    (∑ x, advantage D T (parity n) x) = 0 := by
  simpa using hb.blind π.hard hd

end Layout

end QGCT.Quantum.SatCorrelation
