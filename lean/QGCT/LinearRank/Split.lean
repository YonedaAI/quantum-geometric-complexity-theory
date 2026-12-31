module

public import QGCT.LinearRank.Ingleton

/-!
# Splitting a fair bit

Let `U = T ∧ Q`, `V = ¬T ∧ Q` and `W = T ∧ ¬Q`. The ranks of `U` and
`V` given `T` differ by at most one gate. Their sum controls the rank
of `Q` given `T`. The rank of the pair `(U, W)` in turn controls that
of `(U, T)`, since `T` is their disjunction.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical

def U (Q : Bit) := meet x₅ Q
def V (Q : Bit) := meet (neg x₅) Q
def W (Q : Bit) := meet x₅ (neg Q)
def joint (p : Rank Bit) (Q : Bit) := p.value ({U Q} ∪ {W Q})

namespace Symmetric

variable {p : Rank Bit} {b : ℝ} (s : Symmetric p) (g : GateBound p b)

include s g

theorem split_lower (Q : Bit) (hQ : p.gain {Q} four ≤ 2 * b)
    (hsym : p.gain {V Q} {neg x₅} = p.gain {U Q} {x₅}) :
    2 * marginal p + p.value {Q} - defect p - 6 * b ≤ 2 * joint p Q := by
  have h₁ : p.value {Q} - defect p - 2 * b ≤ p.gain {Q} {x₅} := by
    have ht := p.info_le_gain {Q} {x₅} four
    rw [p.info_comm four] at ht
    have hu := s.info_new
    change p.info {x₅} four ≤ defect p at hu
    unfold Rank.info at ht hu
    unfold Rank.gain
    linarith
  have h₂ : p.gain {V Q} {x₅} ≤ p.gain {U Q} {x₅} + b := by
    apply (p.gain_triangle _ {neg x₅} _).trans
    rw [hsym]
    exact add_le_add le_rfl (g.not rfl)
  have h₃ : p.gain {Q} {x₅} ≤ p.gain {U Q} {x₅} + p.gain {V Q} {x₅} + b := by
    have he : join (U Q) (V Q) = Q := by
      funext x
      simp only [join, U, V, meet, neg]
      cases x₅ x <;> simp
    simpa only [he] using g.join_le {x₅} (U Q) (V Q)
  have h₄ : p.value ({U Q} ∪ {x₅}) ≤ joint p Q + b := by
    have he : join (U Q) (W Q) = x₅ := by
      funext x
      simp only [join, U, W, meet, neg]
      cases x₅ x <;> cases Q x <;> rfl
    have ht := g.or (show U Q ∈ ({U Q} : Bits) ∪ {W Q} from Or.inl rfl)
      (show W Q ∈ _ from Or.inr rfl)
    rw [he] at ht
    apply p.value_le_of_gain_le
    apply (p.gain_subadd _ _ _).trans
    rw [p.gain_zero Set.subset_union_left, zero_add]
    exact ht
  have h₅ : p.gain {U Q} {x₅} = p.value ({U Q} ∪ {x₅}) - marginal p := by
    rw [Rank.gain, s.fifth_bit]
  linarith

/-- Upper bound for the fair split. Replacing the bit in `V` by an
independent copy leaves the full histogram of `(U,V,T)` unchanged. -/
theorem split_fair_upper :
    2 * joint p x₃ ≤ 3 * marginal p + defect p + 11 * b := by
  have h₁ : p.gain {U x₃} {x₅} ≤ p.gain {V x₃} {x₅} + b := by
    have he : p.gain {U x₃} {neg x₅} = p.gain {V x₃} {x₅} := by
      apply s.cond
      rintro ⟨(_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
    apply (p.gain_triangle _ {neg x₅} _).trans
    rw [he]
    exact add_le_add le_rfl (g.not rfl)
  have h₂ (Y : Bit) : p.gain {V Y} ({Y} ∪ {x₅}) ≤ 2 * b := by
    apply (g.meet_le _ _ _).trans
    rw [p.gain_zero Set.subset_union_left]
    linarith [g.not (show x₅ ∈ ({Y} : Bits) ∪ {x₅} from Or.inr rfl)]
  have h₃ := g.and (show x₅ ∈ ({x₃} : Bits) ∪ {x₅} from Or.inr rfl) (show x₃ ∈ _ from Or.inl rfl)
  change p.gain {U x₃} ({x₃} ∪ {x₅}) ≤ b at h₃
  have h₄ : p.cmi {U x₃} {V x₃} {x₅} ≤ defect p + 3 * b := by
    have he : p.cmi {U x₃} {V x₃} {x₅} = p.cmi {U x₃} {V x₁} {x₅} := by
      apply s.cmi
      rintro ⟨(_|_), (_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
    rw [he]
    apply (p.cmi_transfer _ _ {x₃} {x₁} _).trans
    have hi := p.info_transfer {x₃} ({x₁} ∪ {x₅}) second (third ∪ first)
    rw [p.gain_zero (Set.singleton_subset_iff.mpr (Or.inl rfl)), p.gain_zero
      (Set.union_subset (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))
        (Set.singleton_subset_iff.mpr (Or.inl (Or.inl rfl))))] at hi
    linarith [s.info_pair_rest, p.cmi_le_info {x₃} {x₁} {x₅}, h₂ x₁]
  have h₅ : p.gain ({U x₃} ∪ {V x₃}) {x₅} ≤ marginal p + 3 * b := by
    apply (p.gain_triangle_cond _ {x₃} _).trans
    have ht := p.gain_subadd {U x₃} {V x₃} ({x₃} ∪ {x₅})
    linarith [h₂ x₃, p.gain_le {x₃} {x₅}, s.third_bit]
  have h₆ : joint p x₃ ≤ p.value ({U x₃} ∪ {x₅}) + 2 * b := by
    have he : W x₃ = meet x₅ (neg (U x₃)) := by
      funext x
      simp only [W, meet, U, neg]
      cases x₅ x <;> rfl
    apply p.value_le_of_gain_le
    apply (p.gain_subadd _ _ _).trans
    rw [p.gain_zero Set.subset_union_left, zero_add, he]
    apply (g.meet_le _ _ _).trans
    rw [p.gain_zero Set.subset_union_right]
    linarith [g.not (show U x₃ ∈ ({U x₃} : Bits) ∪ {x₅} from Or.inl rfl)]
  have h₇ : p.gain {U x₃} {x₅} = p.value ({U x₃} ∪ {x₅}) - marginal p := by
    rw [Rank.gain, s.fifth_bit]
  unfold Rank.cmi at h₄
  linarith

theorem quarter_lower :
    2 * marginal p + p.value {quarter₁} - defect p - 6 * b ≤ 2 * joint p quarter₁ := by
  apply s.split_lower g
  · have h := g.and (show x₁ ∈ four from Or.inl (Or.inl rfl)) (show x₂ ∈ _ from Or.inl (Or.inr rfl))
    exact h.trans (by linarith [g.nonneg])
  · apply s.cond
    rintro ⟨(_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem eighth_lower :
    2 * marginal p + p.value {eighth} - defect p - 6 * b ≤ 2 * joint p eighth := by
  apply s.split_lower g
  · have h := g.and (show x₁ ∈ four from Or.inl (Or.inl rfl)) (show x₂ ∈ _ from Or.inl (Or.inr rfl))
    change p.gain {quarter₁} four ≤ b at h
    apply (g.meet_le _ _ _).trans
    rw [p.gain_zero (Set.singleton_subset_iff.mpr (show x₃ ∈ four from Or.inr (Or.inl rfl)))]
    linarith
  · apply s.cond
    rintro ⟨(_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

end Symmetric

end QGCT.LinearRank
