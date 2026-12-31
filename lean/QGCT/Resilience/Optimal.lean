module

public import QGCT.Resilience.Loss

/-!
# The best observable in mean square and the exact residual energy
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

/-- The explained energy, in units of a single normalized codeword. -/
def gain (V : E → Matrix A I ℂ) (P : Matrix (E × I) (E × I) ℂ) :=
  ∑ i, energy (ket V i * rows P i)

theorem best [DecidableEq I] (h : Encodes V) (hu : DistinctOn F U)
    {P : Matrix (E × I) (E × I) ℂ} (hP : Orth P) (hp : cut V * P = cut V)
    {L : Matrix (E × I) A ℂ} (hd : P = L * cut V) :
    IsLeast (Set.range (loss V F U)) (Fintype.card I - gain V P) := by
  let B (S : Finset J) := target V F S * L
  have optimal : loss V F U B = Fintype.card I - gain V P := by
    have he (S : Finset J) : energy (target V F S - B S * cut V) =
        Fintype.card I - energy (target V F S * P) := by
      have hh := hP.split (target V F S)
      rw [test_mass h] at hh
      unfold B
      rw [Matrix.mul_assoc,←hd]
      linarith only [hh]
    rw [loss,div_eq_iff (by positivity)]
    simp only [he,Finset.sum_sub_distrib,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat,target_mul,parseval hu,gain]
    ring
  refine ⟨⟨B,optimal⟩,?_⟩
  rintro _ ⟨D,rfl⟩
  rw [←optimal,loss,loss]
  refine div_le_div_of_nonneg_right (sum_le_sum fun S _ => ?_) (by positivity)
  have hh := hP.residual (target V F S) (D S * cut V) (by rw [Matrix.mul_assoc,hp])
  unfold B
  rw [Matrix.mul_assoc,←hd]
  linarith only [hh,hP.split (target V F S)]

theorem saturates [DecidableEq I] (h : Encodes V) (hu : DistinctOn F U)
    (hv : ∀ L : Matrix (E × I) A ℂ, ∀ i,
      profile V i * rows (L * cut V)ᴴ i = rows (L * cut V)ᴴ i) :
    IsLeast (Set.range (loss V F U)) ((Fintype.card I:ℝ) - (cut V).rank) := by
  obtain ⟨P,hP,hv',hr,L,hl⟩ := project (cut V)
  have hh (i : I) : energy (ket V i * rows P i) = energy (rows P i) := by
    rw [gram,gram,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (ket V i)ᴴ,
      ket_gram,show P = (L * cut V)ᴴ by rw [←hl,hP.1],hv]
  have hg : gain V P = (cut V).rank := by
    simp only [gain,hh,partition,hP.price,hr]
  rw [←hg]
  exact best h hu hP hv' hl
end QGCT.Resilience
