module

public import QGCT.LinearRank.Local

/-!
# The two Ingleton estimates

For a pair of independent bits with common bias either one half or one quarter,
an AND and an OR (or NOR) carry little common information when the defect is
small. The crucial input is a second copy of the second bit. The histogram of
the conditioning bit, AND and OR stays fixed when only the OR uses that copy.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical

def quarter₁ := meet x₁ x₂
def quarter₂ := meet x₃ x₄
def quarter₃ := meet x₅ x₆
def eighth := meet quarter₁ x₃

def low := meet quarter₁ quarter₂
def high := join quarter₁ quarter₂

namespace Symmetric

variable {p : Rank Bit} {b τ : ℝ} (s : Symmetric p) (g : GateBound p b)
  (i : ∀ X Y, p.andOrGap X Y ≤ τ)

include s g i

/-- The only use of Ingleton is on four individual variables. -/
theorem gate_info (X Y Z : Bit)
    (hX : p.gain {X} first ≤ b) (hY : p.gain {Y} second ≤ b) (hZ : p.gain {Z} third ≤ b)
    (hcopy : p.cmi {meet X Y} {join X Y} {X} = p.cmi {meet X Y} {join X Z} {X})
    (hswap : p.cmi {meet X Y} {join X Y} {Y} = p.cmi {meet X Y} {join X Y} {X}) :
    p.info {meet X Y} {join X Y} ≤ 3 * defect p + 12 * b + τ := by
  have h₁ : p.info {X} {Y} ≤ defect p + 2 * b :=
    (p.info_transfer _ _ first second).trans (by linarith [s.info_pair])
  have h₂ : p.info {Y} ({Z} ∪ {X}) ≤ defect p + 3 * b := by
    have h₀ := p.gain_subadd {Z} {X} (third ∪ first)
    have h₃ := p.gain_anti {Z} (show third ⊆ third ∪ first from Set.subset_union_left)
    have h₄ := p.gain_anti {X} (show first ⊆ third ∪ first from Set.subset_union_right)
    exact (p.info_transfer _ _ second (third ∪ first)).trans (by linarith [s.info_pair_rest])
  have h₃ : p.cmi {meet X Y} {join X Y} {X} ≤ defect p + 5 * b := by
    rw [hcopy]
    have h₀ := g.and (show X ∈ ({Y} : Bits) ∪ {X} from Or.inr rfl) (show Y ∈ _ from Or.inl rfl)
    have h₄ := g.or (show X ∈ ({Z} : Bits) ∪ {X} from Or.inr rfl) (show Z ∈ _ from Or.inl rfl)
    exact (p.cmi_transfer _ _ {Y} {Z} {X}).trans
      (by linarith [p.cmi_le_info {Y} {Z} {X}])
  have he := i X Y
  unfold Rank.andOrGap Rank.gap at he
  linarith

theorem fair_info_slack :
    p.info {meet x₁ x₃} {neg (join x₁ x₃)} ≤ 3 * defect p + 14 * b + τ := by
  have hn := g.not (show join x₁ x₃ ∈ ({join x₁ x₃} : Bits) from rfl)
  have ht := p.info_le_gain {neg (join x₁ x₃)} {meet x₁ x₃} {join x₁ x₃}
  rw [p.info_comm, p.info_comm {join x₁ x₃}] at ht
  suffices p.info {meet x₁ x₃} {join x₁ x₃} ≤ 3 * defect p + 12 * b + τ by
    linarith [g.nonneg]
  apply s.gate_info g i x₁ x₃ x₅
  · rw [p.gain_zero (Set.singleton_subset_iff.mpr (Or.inl rfl))]
    exact g.nonneg
  · rw [p.gain_zero (Set.singleton_subset_iff.mpr (Or.inl rfl))]
    exact g.nonneg
  · rw [p.gain_zero (Set.singleton_subset_iff.mpr (Or.inl rfl))]
    exact g.nonneg
  · apply s.cmi
    rintro ⟨(_|_), (_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  · apply s.cmi
    rintro ⟨(_|_), (_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem quarter_info_slack : p.info {low} {high} ≤ 3 * defect p + 14 * b + τ := by
  suffices p.info {low} {high} ≤ 3 * defect p + 12 * b + τ by linarith [g.nonneg]
  apply s.gate_info g i quarter₁ quarter₂ quarter₃
  · exact g.and (Or.inl rfl) (Or.inr rfl)
  · exact g.and (Or.inl rfl) (Or.inr rfl)
  · exact g.and (Or.inl rfl) (Or.inr rfl)
  · apply s.cmi
    rintro ⟨(_|_), (_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  · apply s.cmi
    rintro ⟨(_|_), (_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

omit i

theorem fair_info (h : p.Ingleton) :
    p.info {meet x₁ x₃} {neg (join x₁ x₃)} ≤ 3 * defect p + 14 * b := by
  simpa only [add_zero] using s.fair_info_slack g (fun X Y => h.approx {meet X Y} {join X Y} {X} {Y})

theorem quarter_info (h : p.Ingleton) : p.info {low} {high} ≤ 3 * defect p + 14 * b := by
  simpa only [add_zero] using s.quarter_info_slack g (fun X Y => h.approx {meet X Y} {join X Y} {X} {Y})

end Symmetric

end QGCT.LinearRank
