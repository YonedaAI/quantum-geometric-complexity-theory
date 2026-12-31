module

public import QGCT.Catalog.SATCoinProbability

/-!
# Average success and expected movement for a fixed finite SAT test

These quantities are defined on genuine input words. The panel map is
injective, so uniform probabilities on pairs induce the uniform law on
its image.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

def Reliable (P : MultiTapePTM k Bool Q) (T : ℕ) (A : Finset (List Bool)) : Prop :=
  (2:ℝ)*A.card ≤ 3*∑ x ∈ A, (chance P T x).toReal

def meanMoves (P : MultiTapePTM k Bool Q) (T : ℕ) (A : Finset (List Bool)) : ℝ :=
  (∑ x ∈ A, ∑ u : BitString T,
    (moves P (P.toNTM.initCfg x) (List.ofFn u) : ℝ)) / (A.card * (2:ℝ)^T)

theorem margin (P : MultiTapePTM k Bool Q) (p q T : ℕ) (z : Point d) :
    ∑ u : BitString T, credit P p q z u =
      (2:ℝ)^T * (2*(chance P T (input p q z)).toReal - 1) := by
  rw [credit_sum,probability,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_pow]
  norm_num
  field_simp

theorem surplus_eq (P : MultiTapePTM k Bool Q) (d p q T : ℕ) :
    surplus P d p q T = (2:ℝ)^T *
      (2*(∑ x ∈ Parity.exam d p q, (chance P T x).toReal) - population d) := by
  simp only [surplus,margin,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,population,Parity.exam,sum_image (input_injective _ _ _).injOn]

theorem reliable (P : MultiTapePTM k Bool Q) (d p q T : ℕ) :
    Reliable P T (Parity.exam d p q) ↔ volume d T ≤ 3*surplus P d p q T := by
  rw [surplus_eq,volume,mul_comm (population d),← mul_assoc, mul_comm (3:ℝ),mul_assoc,
    mul_le_mul_iff_right₀ (show (0:ℝ)<2^T by positivity)]
  have he : ((Parity.exam d p q).card : ℝ) = population d := by
    rw [Parity.exam,card_image_of_injective _ (input_injective _ _ _),card_univ,population]
  rw [Reliable,he]
  constructor <;> intro h <;> linarith

theorem spent_eq (P : MultiTapePTM k Bool Q) (d p q T S : ℕ) :
    spent P d p q T S =
      ((costBits k Q T S : ℝ) * meanMoves P T (Parity.exam d p q)) * volume d T := by
  have he : ((Parity.exam d p q).card : ℝ) * (2:ℝ)^T = volume d T := by
    rw [Parity.exam,card_image_of_injective _ (input_injective _ _ _),card_univ,volume,population]
  rw [meanMoves,he,mul_assoc,div_mul_cancel₀ _ (volume_pos _ _).ne']
  simp only [spent,expense,Nat.cast_mul,← mul_sum,Parity.exam,sum_image (input_injective _ _ _).injOn]

theorem mean_bound [Finite Q] (H : Bounds P d p q T S) (hd : 16 ≤ d)
    (hr : Reliable P T (Parity.exam d p q)) :
    (gapLength p q : ℝ) * d ≤ 8 * ((costBits k Q T S : ℝ) * meanMoves P T (Parity.exam d p q)) := by
  apply le_of_mul_le_mul_right _ (volume_pos d T)
  rw [mul_assoc 8,← spent_eq]
  exact H.average hd ((reliable _ _ _ _ _).mp hr)


end Coins

end QGCT.Catalog.Split
