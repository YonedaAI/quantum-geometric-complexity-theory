module

public import QGCT.Resilience.Twists

/-!
# Loss in the recoverable signs forces geometric capacity with sharp coefficient
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

variable {V : E → Matrix A I ℂ} {F : J → I → Bool} {U : Finset J}

/-- Squared Hilbert-Schmidt loss, averaged over all products of the tested signs.
A different, unrestricted boundary operator is allowed for every product. -/
def loss (V : E → Matrix A I ℂ) (F : J → I → Bool) (U : Finset J)
    (B : Finset J → Matrix A A ℂ) :=
  (∑ S ∈ U.powerset, energy (target V F S - B S * cut V)) / (2:ℝ)^U.card

theorem lower [DecidableEq I] (h : Encodes V) (hu : DistinctOn F U)
    (B : Finset J → Matrix A A ℂ) :
    (Fintype.card I : ℝ) - (cut V).rank ≤ loss V F U B := by
  obtain ⟨P,hP,he,hr,_⟩ := project (cut V)
  have per (S : Finset J) : (Fintype.card I:ℝ) - energy (target V F S * P) ≤
      energy (target V F S - B S * cut V) := by
    have hh := hP.residual (target V F S) (B S * cut V) (by rw [Matrix.mul_assoc,he])
    rw [test_mass h] at hh
    exact sub_le_iff_le_add'.mpr hh
  have hall := sum_le_sum (s:=U.powerset) (fun S _ => per S)
  rw [Finset.sum_sub_distrib,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hall
  have hb := compressed h hu P
  rw [hP.price,hr] at hb
  rw [loss,le_div_iff₀ (by positivity),mul_comm,mul_sub]
  exact (sub_le_sub_left hb _).trans hall

theorem capacity [DecidableEq I] (h : Encodes V) (hu : DistinctOn F U)
    (B : Finset J → Matrix A A ℂ) {ε : ℝ} (he : loss V F U B ≤ ε * Fintype.card I) :
    (1-ε) * Fintype.card I ≤ ((cut V).rank : ℝ) ∧
      ((cut V).rank : ℝ) ≤ Fintype.card A := by
  constructor
  · linarith only [lower h hu B,he]
  exact_mod_cast (cut V).rank_le_card_height
end QGCT.Resilience
