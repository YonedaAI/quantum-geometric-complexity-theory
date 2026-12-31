module

public import QGCT.LinearRank.Experiment
public import QGCT.LinearRank.Shearer

/-!
# Six masks out of sixteen

The first four bits give sixteen labels. We mask the fifth bit by each
label separately. Every label occurs in exactly six translates of the
event that the first and second pairwise ANDs disagree. Their translates
permute the rows and change the side information by at most four gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Finset

def differs (a : Label) : Bool := (a.1.1 && a.1.2) ^^ (a.2.1 && a.2.2)
def labels : Finset Label := univ.filter (fun a => differs a)
def mask (a : Label) (x : Row) := x₅ x && decide (x.1 = a)

theorem labels_card : labels.card = 6 := by decide

theorem label_count : Fintype.card Label = 16 := by decide

theorem all_masks : disjunction univ mask = x₅ := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [disjunction, mask]

def toggle (d a : Label) : Label :=
  ((d.1.1 ^^ a.1.1, d.1.2 ^^ a.1.2), (d.2.1 ^^ a.2.1, d.2.2 ^^ a.2.2))

theorem toggle_comm (d a : Label) : toggle d a = toggle a d := by
  simp only [toggle, Bool.xor_comm]

theorem toggle_inv (d : Label) : Function.Involutive (toggle d) := by
  intro a
  simp [toggle]

def translate (d : Label) : Set Label := toggle d '' ↑labels

/-- Every label lies in precisely six translated events. -/
theorem translate_cover (a : Label) :
    6 ≤ ∑ d, if a ∈ translate d then (1 : ℝ) else 0 := by
  have he : (∑ d, if a ∈ translate d then (1 : ℝ) else 0) =
      ∑ x, if x ∈ labels then (1 : ℝ) else 0 := by
    apply Fintype.sum_equiv ((toggle_inv a).toPerm _)
    intro d
    have hm : a ∈ translate d ↔ toggle a d ∈ labels := by
      rw [toggle_comm]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [toggle_inv d x]
        exact hx
      · exact fun hx => ⟨toggle d a, hx, toggle_inv d a⟩
    simp only [hm, Function.Involutive.coe_toPerm]
    by_cases ht : toggle a d ∈ labels <;> simp [ht]
  rw [he, Fintype.sum_ite_mem labels (fun _ => (1 : ℝ)), Finset.sum_const, labels_card]
  norm_num

def rowPerm (d : Label) : Equiv.Perm Row :=
  Function.Involutive.toPerm (fun x => (toggle d x.1, x.2)) (by
    intro x
    simp [toggle_inv d x.1])

def flip (d : Label) (f : Bit) : Bit := f ∘ rowPerm d

theorem flip_mask (d a : Label) : flip d (mask a) = mask (toggle d a) := by
  funext x
  change (x₅ x && decide (toggle d x.1 = a)) = (x₅ x && decide (x.1 = toggle d a))
  simp only [(toggle_inv d).eq_iff]

theorem flip_set (d : Label) :
    mask '' (translate d) = flip d '' (mask '' ↑labels) := by
  simp only [translate, Set.image_image, flip_mask]

variable {p : Rank Bit} {b : ℝ}

theorem GateBound.toggled_le (g : GateBound p b) (c : Bool) {f : Bit} (hf : f ∈ four) :
    p.gain {fun x => c ^^ f x} four ≤ b := by
  cases c
  · simp only [Bool.false_xor]
    rw [p.gain_zero (Set.singleton_subset_iff.mpr hf)]
    exact g.nonneg
  · simp only [Bool.true_xor]
    exact g.not hf

theorem GateBound.flip_le (g : GateBound p b) (d : Label) :
    p.gain (flip d '' four) four ≤ 4 * b := by
  have h₁ : p.gain {flip d x₁} four ≤ b := g.toggled_le d.1.1 (f := x₁) (Or.inl (Or.inl rfl))
  have h₂ : p.gain {flip d x₂} four ≤ b := g.toggled_le d.1.2 (f := x₂) (Or.inl (Or.inr rfl))
  have h₃ : p.gain {flip d x₃} four ≤ b := g.toggled_le d.2.1 (f := x₃) (Or.inr (Or.inl rfl))
  have h₄ : p.gain {flip d x₄} four ≤ b := g.toggled_le d.2.2 (f := x₄) (Or.inr (Or.inr rfl))
  conv_lhs =>
    arg 2
    simp only [four, first, second, Set.image_union, Set.image_singleton]
  apply (p.gain_subadd _ _ _).trans
  linarith [p.gain_subadd {flip d x₁} {flip d x₂} four, p.gain_subadd {flip d x₃} {flip d x₄} four]

namespace Symmetric

variable (s : Symmetric p) (g : GateBound p b)

include s g

theorem translated_masks_le (d : Label) :
    p.gain (mask '' translate d) four ≤ p.gain (mask '' ↑labels) four + 4 * b := by
  rw [flip_set]
  apply (p.gain_triangle _ (flip d '' four) _).trans
  apply add_le_add _ (g.flip_le d)
  rw [Rank.gain, Rank.gain, ← Set.image_union]
  exact le_of_eq (congrArg₂ (· - ·) (s (rowPerm d) _) (s (rowPerm d) _))

theorem all_masks_lower :
    marginal p - defect p - 15 * b ≤ p.gain (mask '' Set.univ) four := by
  have h := g.disjunction_le (mask '' Set.univ) univ mask univ_nonempty
    (fun _ _ => Set.mem_image_of_mem _ (Set.mem_univ _))
  rw [all_masks, Finset.card_univ, label_count] at h
  norm_num only [Nat.cast_ofNat] at h
  have ht := p.gain_triangle {x₅} (mask '' Set.univ) four
  have h₀ := s.info_new
  rw [Rank.info, s.fifth_bit] at h₀
  change p.value ({x₅} ∪ four) - p.value four ≤ _ at ht
  linarith

/-- Rank in the six active labels is at least a three-eighths fraction
of the fresh bit's rank, up to the stated gate and independence terms. -/
theorem masks_lower :
    6 * (marginal p - defect p - 15 * b) ≤ 16 * (p.gain (mask '' ↑labels) four + 4 * b) := by
  have hs := ((p.contract four).pull mask).shearer_uniform translate 6 translate_cover
  simp only [Rank.pull_value, Rank.contract_value] at hs
  have hu := Finset.sum_le_sum (s := univ) (fun d _ => s.translated_masks_le g d)
  rw [Finset.sum_const, Finset.card_univ, label_count, nsmul_eq_mul, Nat.cast_ofNat] at hu
  linarith [s.all_masks_lower g]

end Symmetric

end QGCT.LinearRank
