module

public import QGCT.LinearRank.Masks
public import QGCT.LinearRank.Ingleton

/-!
# Recovering the masks

On the six active labels, a fresh bit and its complement determine which of
the two quarter-biased bits is true. The resulting AND and OR are unchanged.
All six masks can be recovered from one fresh output, the selector bits, four
shared negations, and four AND gates per mask.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical
open Finset

def fresh₁ (x : Row) := if differs x.1 then x₅ x else low x
def fresh₂ (x : Row) := if differs x.1 then !(x₅ x) else low x
def fresh : Bits := {fresh₁} ∪ {fresh₂}
def extremes : Bits := {low} ∪ {high}

theorem meet_fresh : meet fresh₁ fresh₂ = low := by
  funext x
  revert x
  decide

theorem join_fresh : join fresh₁ fresh₂ = high := by
  funext x
  revert x
  decide

def lit (c : Bool) (f : Bit) : Bit := if c then f else neg f

theorem lit_true (c : Bool) (f : Bit) (x : Row) : lit c f x = true ↔ f x = c := by
  cases c <;> simp [lit, neg]

/-- Four ANDs per active label, with all polarities available. -/
theorem mask_eq {a : Label} (ha : a ∈ labels) :
    mask a = meet (meet (meet (meet fresh₁ (lit a.1.1 x₁)) (lit a.1.2 x₂))
      (lit a.2.1 x₃)) (lit a.2.2 x₄) := by
  funext x
  have hd := (Finset.mem_filter.mp ha).2
  apply Bool.eq_iff_iff.mpr
  simp only [mask, Bool.and_eq_true, decide_eq_true_eq, meet, lit_true]
  have he : x.1 = a ↔ x₁ x = a.1.1 ∧ x₂ x = a.1.2 ∧ x₃ x = a.2.1 ∧ x₄ x = a.2.2 := by
    simp only [Prod.ext_iff, x₁, x₂, x₃, x₄, and_assoc]
  simp only [and_assoc, ← he]
  by_cases hx : x.1 = a <;> simp [hx, fresh₁, hd]

def negative : Bits := neg '' four
def prepared : Bits := negative ∪ (fresh ∪ four)

theorem lit_mem (c : Bool) {f : Bit} (hf : f ∈ four) : lit c f ∈ prepared := by
  cases c
  · exact Or.inl (Set.mem_image_of_mem neg hf)
  · exact Or.inr (Or.inr hf)

namespace GateBound

variable {p : Rank Bit} {b : ℝ} (g : GateBound p b)

include g

theorem add_literal {f h : Bit} {S : Bits} (hh : h ∈ S) :
    p.gain {meet f h} S ≤ p.gain {f} S + b := by
  apply (g.meet_le _ _ _).trans
  rw [p.gain_zero (Set.singleton_subset_iff.mpr hh), add_zero]

theorem mask_cost {a : Label} (ha : a ∈ labels) :
    p.gain {mask a} prepared ≤ 4 * b := by
  rw [mask_eq ha]
  have h₁ := lit_mem a.1.1 (show x₁ ∈ four from Or.inl (Or.inl rfl))
  have h₂ := lit_mem a.1.2 (show x₂ ∈ four from Or.inl (Or.inr rfl))
  have h₃ := lit_mem a.2.1 (show x₃ ∈ four from Or.inr (Or.inl rfl))
  have h₄ := lit_mem a.2.2 (show x₄ ∈ four from Or.inr (Or.inr rfl))
  have h₀ := g.and (show fresh₁ ∈ prepared from Or.inr (Or.inl (Or.inl rfl))) h₁
  exact (g.add_literal h₄).trans ((add_le_add_left (g.add_literal h₃) _).trans
    ((add_le_add_left (add_le_add_left (g.add_literal h₂) _) _).trans (by linarith)))

theorem negative_cost : p.gain negative four ≤ 4 * b := by
  have h₁ := g.not (show x₁ ∈ four from Or.inl (Or.inl rfl))
  have h₂ := g.not (show x₂ ∈ four from Or.inl (Or.inr rfl))
  have h₃ := g.not (show x₃ ∈ four from Or.inr (Or.inl rfl))
  have h₄ := g.not (show x₄ ∈ four from Or.inr (Or.inr rfl))
  conv_lhs =>
    arg 2
    simp only [negative, four, first, second, Set.image_union, Set.image_singleton]
  apply (p.gain_subadd _ _ _).trans
  linarith [p.gain_subadd {neg x₁} {neg x₂} four, p.gain_subadd {neg x₃} {neg x₄} four]

theorem masks_cost : p.gain (mask '' ↑labels) (fresh ∪ four) ≤ 28 * b := by
  have h := p.gain_image prepared mask labels (fun _ ha => g.mask_cost ha)
  rw [labels_card, Nat.cast_ofNat] at h
  have h₀ := (p.gain_anti negative (show four ⊆ fresh ∪ four from Set.subset_union_right)).trans
    g.negative_cost
  apply (p.gain_triangle_cond _ negative _).trans
  unfold prepared at h
  linarith

theorem extremes_cost : p.gain extremes fresh ≤ 2 * b := by
  have h₀ : fresh₁ ∈ fresh := Or.inl rfl
  have h₁ : fresh₂ ∈ fresh := Or.inr rfl
  have hl := g.and h₀ h₁
  have hh := g.or h₀ h₁
  rw [meet_fresh] at hl
  rw [join_fresh] at hh
  exact (p.gain_subadd {low} {high} fresh).trans (by linarith)

theorem extremes_from_four : p.gain extremes four ≤ 4 * b := by
  let P : Bits := {quarter₁} ∪ {quarter₂}
  have h₁ : p.gain {quarter₁} four ≤ b :=
    g.and (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
  have h₂ : p.gain {quarter₂} four ≤ b :=
    g.and (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have h₃ : p.gain {low} P ≤ b := g.and (Or.inl rfl) (Or.inr rfl)
  have h₄ : p.gain {high} P ≤ b := g.or (Or.inl rfl) (Or.inr rfl)
  have h₅ : p.gain P four ≤ 2 * b := (p.gain_subadd {quarter₁} {quarter₂} four).trans (by linarith)
  have h₆ : p.gain extremes P ≤ 2 * b := (p.gain_subadd {low} {high} P).trans (by linarith)
  exact (p.gain_triangle _ P _).trans (by linarith)

end GateBound

namespace Symmetric

variable {p : Rank Bit} {b : ℝ} (s : Symmetric p) (g : GateBound p b)

include s

theorem fresh_upper : p.value fresh ≤ 2 * p.value {quarter₁} := by
  have h₁ : p.value {fresh₁} = p.value {quarter₁} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have h₂ : p.value {fresh₂} = p.value {quarter₁} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  exact (p.subadd {fresh₁} {fresh₂}).trans (by linarith)

include g

/-- Three-eighths of the marginal rank persists after learning both
extremes, subject to an explicit loss for gates and lack of additivity. -/
theorem fresh_lower :
    3 * (marginal p - defect p) - 8 * 42 * b ≤ 8 * p.gain fresh extremes := by
  linarith [s.masks_lower g, g.masks_cost, g.extremes_from_four,
    p.gain_triangle_cond (mask '' ↑labels) fresh four, p.gain_triangle fresh extremes four, g.nonneg]

theorem extremes_upper :
    8 * p.value extremes ≤ 16 * p.value {quarter₁} - 3 * (marginal p - defect p) + 8 * 44 * b := by
  have h₁ := s.fresh_lower g
  have h₂ := g.extremes_cost
  rw [Rank.gain, Set.union_comm] at h₁
  rw [Rank.gain] at h₂
  linarith [s.fresh_upper]

end Symmetric

end QGCT.LinearRank
