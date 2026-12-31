module

public import QGCT.Masking.QueryWitnessGram
public import QGCT.TensorPricing.GraphZero

/-!
# One-sided quantum query capability as a network price comparison

Read the Gram matrices directly from translated moments through order
twice the query budget. For distinct endpoints adding the candidate
raises a binary network price exactly when it is detectable. Both
matrices use the same auxiliary identity in a fixed finite menu.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.TensorPricing
open scoped Classical

namespace Coherent.Witness

variable {P : Type*} [PseudoMetricSpace P] {a b : P} {n t : ℕ}
    {x : BooleanFunction n} {F : Finset (BooleanFunction n)}

def Exposed (a b : P) (D : Data n t) (F : Finset (BooleanFunction n))
    (x : BooleanFunction n) : Prop :=
  ∃ q ∈ Context.fullMenu #(masks n t),
    Context.reading a b (gram D F) q + dist a b ≤ Context.reading a b (gram D (insert x F)) q

theorem exposed_iff (hab : 0 < dist a b) (D : Data n t) :
    Exposed a b D F x ↔ (gram D F).rank < (gram D (insert x F)).rank :=
  (Context.full_rank_iff hab (M := gram D F)
    ((gram D (insert x F)).rank_le_card_width.trans_eq (Fintype.card_coe _))).symm

theorem network_criterion (hab : 0 < dist a b) :
    Possible (cloud F) x t ↔ Exposed (t := t) a b (Recovery.distinct n (2*t)) F x := by
  rw [exposed_iff hab,gram_criterion]

theorem gram_pos (t : ℕ) (hF : F.Nonempty) :
    0 < (gram (t := t) (Recovery.distinct n (2*t)) F).rank := by
  rw [gram_rank]
  exact dimension_pos hF

theorem calibrated_criterion (hab : 0 < dist a b) (hF : F.Nonempty) :
    let M := gram (t := t) (Recovery.distinct n (2*t)) F
    let q := Context.calibration M.rank
    Possible (cloud F) x t ↔
      Context.reading a b M q + dist a b ≤
        Context.reading a b (gram (t := t) (Recovery.distinct n (2*t)) (insert x F)) q := by
  dsimp only
  rw [← Context.calibrated hab (gram_pos t hF),gram_criterion]

theorem exact_criterion (hab : 0 < dist a b) (hF : F.Nonempty) :
    Possible (cloud F) x t ↔
      sInf (networkPrices a b (gram (t := t) (Recovery.distinct n (2*t)) F)) <
      sInf (networkPrices a b (gram (t := t) (Recovery.distinct n (2*t)) (insert x F))) := by
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_networkPrice ..).csInf_eq,
    twoSitePrice,twoSitePrice,mul_lt_mul_iff_right₀ hab,gram_criterion]
  exact ⟨bits_strict (gram_pos t hF),fun h => lt_of_not_ge
    (fun he => h.not_ge (bits_mono (gram_pos t (insert_nonempty ..)) he))⟩

end Coherent.Witness

end QGCT.Masking
