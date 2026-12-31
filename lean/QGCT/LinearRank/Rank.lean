module

public import QGCT.Coverage.Scale

/-!
# Real ranks with Ingleton's inequality

Ranks are normalized, monotone, submodular valuations of sets of variables.
We keep Ingleton's inequality separate from the ordinary polymatroid axioms.
The elementary information inequalities below are valid for any polymatroid.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Finset

variable {α β Ω : Type*}

structure Rank (α : Type*) where
  value : Set α → ℝ
  empty : value ∅ = 0
  mono : Monotone value
  square (S T : Set α) : value (S ∪ T) + value (S ∩ T) ≤ value S + value T

namespace Rank

variable (p : Rank α) {A B C D E : Set α}

def gain (A B : Set α) := p.value (A ∪ B) - p.value B

def info (A B : Set α) := p.value A + p.value B - p.value (A ∪ B)

def cmi (A B C : Set α) := p.gain A C + p.gain B C - p.gain (A ∪ B) C

/-- Ingleton in conditional mutual information form. -/
def Ingleton : Prop := ∀ A B C D : Set α,
  p.info A B ≤ p.cmi A B C + p.cmi A B D + p.info C D

theorem nonneg (A : Set α) : 0 ≤ p.value A :=
  p.empty ▸ p.mono (Set.empty_subset A)

theorem subadd (A B : Set α) : p.value (A ∪ B) ≤ p.value A + p.value B :=
  (le_add_of_nonneg_right (p.nonneg _)).trans (p.square A B)

theorem gain_nonneg (A B : Set α) : 0 ≤ p.gain A B :=
  sub_nonneg.mpr (p.mono Set.subset_union_right)

@[simp] theorem gain_empty (A : Set α) : p.gain A ∅ = p.value A := by
  simp [gain, p.empty]

theorem gain_zero (h : A ⊆ B) : p.gain A B = 0 := by
  rw [gain, Set.union_eq_self_of_subset_left h, sub_self]

theorem gain_le (A B : Set α) : p.gain A B ≤ p.value A :=
  sub_le_iff_le_add.mpr (p.subadd A B)

theorem gain_mono (h : A ⊆ B) (C : Set α) : p.gain A C ≤ p.gain B C :=
  sub_le_sub (p.mono (Set.union_subset_union h Set.Subset.rfl)) le_rfl

theorem gain_anti (A : Set α) (h : B ⊆ C) : p.gain A C ≤ p.gain A B := by
  have hs := p.square (A ∪ B) C
  have hm := p.mono (show B ⊆ (A ∪ B) ∩ C from Set.subset_inter Set.subset_union_right h)
  rw [Set.union_assoc, Set.union_eq_self_of_subset_left h] at hs
  unfold gain
  linarith

theorem chain (A B C : Set α) :
    p.gain (A ∪ B) C = p.gain A (B ∪ C) + p.gain B C := by
  unfold gain
  rw [Set.union_assoc]
  ring

theorem gain_subadd (A B C : Set α) : p.gain (A ∪ B) C ≤ p.gain A C + p.gain B C := by
  rw [p.chain]
  exact add_le_add_left (p.gain_anti _ Set.subset_union_right) _

theorem gain_triangle (A B C : Set α) : p.gain A C ≤ p.gain A B + p.gain B C := by
  apply (p.gain_mono (Set.subset_union_left (s := A) (t := B)) C).trans
  rw [p.chain]
  exact add_le_add_left (p.gain_anti _ Set.subset_union_left) _

theorem gain_triangle_cond (A B C : Set α) : p.gain A C ≤ p.gain A (B ∪ C) + p.gain B C := by
  rw [← p.chain]
  exact p.gain_mono Set.subset_union_left _

theorem value_le_of_gain_le {x : ℝ} (h : p.gain A B ≤ x) : p.value A ≤ p.value B + x := by
  have hm := p.mono (show A ⊆ A ∪ B from Set.subset_union_left)
  unfold gain at h
  linarith

theorem info_nonneg (A B : Set α) : 0 ≤ p.info A B := sub_nonneg.mpr (p.subadd A B)

theorem info_comm (A B : Set α) : p.info A B = p.info B A := by
  rw [info, info, Set.union_comm, add_comm]

theorem info_le_gain (A B C : Set α) : p.info A B ≤ p.info C B + p.gain A C := by
  have h := p.gain_triangle C A B
  unfold info gain at *
  rw [Set.union_comm C A] at h
  linarith

theorem info_transfer (A B C D : Set α) :
    p.info A B ≤ p.info C D + p.gain A C + p.gain B D := by
  have h₁ := p.info_le_gain A B C
  have h₂ := p.info_le_gain B C D
  rw [p.info_comm B C, p.info_comm D C] at h₂
  linarith

theorem cmi_nonneg (A B C : Set α) : 0 ≤ p.cmi A B C :=
  sub_nonneg.mpr (p.gain_subadd _ _ _)

theorem cmi_comm (A B C : Set α) : p.cmi A B C = p.cmi B A C := by
  rw [cmi, cmi, Set.union_comm, add_comm]

theorem cmi_eq (A B C : Set α) : p.cmi A B C = p.gain A C - p.gain A (B ∪ C) := by
  rw [cmi, p.chain]
  ring

theorem cmi_le_info (A B C : Set α) : p.cmi A B C ≤ p.info A (B ∪ C) := by
  rw [p.cmi_eq]
  have h := p.gain_le A C
  unfold info gain at *
  linarith

/-- Conditional data processing with an additive price for producing the
new variables from the old ones and the common background. -/
theorem cmi_transfer (A B C D E : Set α) :
    p.cmi A B E ≤ p.cmi C D E + p.gain A (C ∪ E) + p.gain B (D ∪ E) := by
  have h₃ := p.gain_triangle_cond (C ∪ D) (A ∪ B) E
  have h₄ := p.gain_subadd C D (A ∪ B ∪ E)
  have h₅ := p.gain_anti C (show A ∪ E ⊆ A ∪ B ∪ E from
    Set.union_subset_union Set.subset_union_left Set.Subset.rfl)
  have h₆ := p.gain_anti D (show B ∪ E ⊆ A ∪ B ∪ E from
    Set.union_subset_union Set.subset_union_right Set.Subset.rfl)
  have e₁ : p.gain C (A ∪ E) = p.gain A (C ∪ E) + p.gain C E - p.gain A E := by
    rw [← p.chain, Set.union_comm A C, p.chain]
    ring
  have e₂ : p.gain D (B ∪ E) = p.gain B (D ∪ E) + p.gain D E - p.gain B E := by
    rw [← p.chain, Set.union_comm B D, p.chain]
    ring
  unfold cmi
  linarith

/-- Contraction by an arbitrary background. -/
def contract (Z : Set α) : Rank α where
  value A := p.gain A Z
  empty := p.gain_zero (Set.empty_subset _)
  mono _ _ h := p.gain_mono h _
  square A B := by
    have hs := p.square (A ∪ Z) (B ∪ Z)
    rw [show (A ∪ Z) ∪ (B ∪ Z) = (A ∪ B) ∪ Z by ext; simp; tauto,
      show (A ∪ Z) ∩ (B ∪ Z) = (A ∩ B) ∪ Z by ext; simp; tauto] at hs
    unfold gain
    linarith

@[simp] theorem contract_value (A Z : Set α) : (p.contract Z).value A = p.gain A Z := rfl

/-- Pull a rank back along a relabeling. Injectivity is unnecessary. -/
def pull (f : β → α) : Rank β where
  value A := p.value (f '' A)
  empty := by rw [Set.image_empty, p.empty]
  mono _ _ h := p.mono (Set.image_mono h)
  square A B := by
    rw [Set.image_union]
    exact (add_le_add le_rfl (p.mono (Set.image_inter_subset _ _ _))).trans (p.square _ _)

@[simp] theorem pull_value (f : β → α) (A : Set β) : (p.pull f).value A = p.value (f '' A) := rfl

def average [Fintype Ω] (q : Ω → Rank α) : Rank α where
  value A := 𝔼 w, (q w).value A
  empty := by simp [Rank.empty]
  mono _ _ h := Finset.expect_le_expect fun _ _ => Rank.mono _ h
  square A B := by
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => Rank.square _ _ _

@[simp] theorem average_value [Fintype Ω] (q : Ω → Rank α) (A : Set α) :
    (average q).value A = 𝔼 w, (q w).value A := rfl

variable {p}

theorem Ingleton.contract (h : p.Ingleton) (Z : Set α) : (p.contract Z).Ingleton := by
  intro A B C D
  have h' := h (A ∪ Z) (B ∪ Z) (C ∪ Z) (D ∪ Z)
  have hz (Y : Set α) : Z ∪ (Z ∪ Y) = Z ∪ Y := by ext; simp
  simp only [info, cmi, gain, contract_value, Set.union_left_comm, Set.union_comm, hz] at h' ⊢
  linarith

theorem Ingleton.pull (h : p.Ingleton) (f : β → α) : (p.pull f).Ingleton := by
  intro A B C D
  simpa only [info, cmi, gain, pull_value, Set.image_union] using!
    h (f '' A) (f '' B) (f '' C) (f '' D)

theorem Ingleton.average [Fintype Ω] (q : Ω → Rank α) (h : ∀ w, (q w).Ingleton) :
    (Rank.average q).Ingleton := by
  intro A B C D
  have he := Finset.expect_le_expect (s := univ) (fun w _ => h w A B C D)
  simpa only [info, cmi, gain, average_value, Finset.expect_add_distrib,
    Finset.expect_sub_distrib] using he

end Rank

end QGCT.LinearRank
