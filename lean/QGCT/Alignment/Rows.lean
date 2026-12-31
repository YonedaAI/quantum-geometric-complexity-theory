module

public import QGCT.Transfer.Phase

/-!
# Two ordered verifier tables and a distinguished label
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

/-- The reference has exactly one rejecting row, at o. -/
def reference (o : I) (g : I → Bool) (i j : I) : Bool :=
  if i = o then false else if g i then g j && decide (j ≤ i) else decide (j = i)

/-- Replace each occupied prefix by the preceding one and return the
entire input predicate at the distinguished row. -/
def source (o : I) (g : I → Bool) (i j : I) : Bool :=
  if i = o then g j else if g i then g j && decide (j < i) else decide (j = i)

@[simp] theorem source_root (o : I) (g : I → Bool) : source o g o = g := by
  ext
  simp [source]

@[simp] theorem reference_root (o : I) (g : I → Bool) : reference o g o = fun _ => false := by
  ext
  simp [reference]

theorem reference_at (hi : i ≠ o) : reference o g i i = true := by
  cases h : g i <;> simp [reference,hi,h]

theorem reference_le (h : reference o g i j = true) : j ≤ i := by
  unfold reference at h
  split at h
  · contradiction
  split at h
  · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  · exact (of_decide_eq_true h).le

theorem reference_decision (o : I) (g : I → Bool) (i : I) :
    (∃ j, reference o g i j = true) ↔ i ≠ o := by
  refine ⟨?_,fun hi => ⟨i,reference_at hi⟩⟩
  rintro ⟨j,hj⟩ rfl
  simp at hj

theorem reference_injective (o : I) (g : I → Bool) : Function.Injective (reference o g) := by
  have mono : ∀ i j, reference o g i = reference o g j → i ≤ j := by
    intro i j hij
    by_cases hi : i = o
    · have hj : j = o := by
        by_contra h
        have ht : reference o g i j = true := by rw [hij]; exact reference_at h
        simp [hi] at ht
      exact (hi.trans hj.symm).le
    exact reference_le (show reference o g j i = true by rw [← hij]; exact reference_at hi)
  exact fun i j e => le_antisymm (mono i j e) (mono j i e.symm)

theorem source_hit (hi : i ≠ o) (h : g i = false) :
    source o g i j = true ↔ j = i := by simp [source,hi,h]

theorem source_active (hi : i = o ∨ g i = true) :
    source o g i j = true ↔ g j = true ∧ (i = o ∨ j < i) := by
  by_cases h : i = o
  · simp [h]
  simp [source,h,hi.resolve_left h]
theorem inactive_unique (hi : i ≠ o) (hg : g i = false)
    (he : source o g i = source o g j) : i = j := by
  have h : source o g j i = true := by rw [← he]; exact (source_hit hi hg).mpr rfl
  by_cases hj : j = o ∨ g j = true
  · exact absurd ((source_active hj).mp h).1 (by simp [hg])
  push Not at hj
  exact (source_hit hj.1 (Bool.eq_false_iff.mpr hj.2)).mp h

theorem active_unique (hi : i = o ∨ g i = true) (hj : j = o ∨ g j = true)
    (he : source o g i = source o g j) : i = j := by
  have prop : ∀ a b, (a = o ∨ g a = true) → (b = o ∨ g b = true) →
      source o g a = source o g b → a ≠ o → b ≠ o ∧ b ≤ a := by
    intro a b ha hb eq h
    have hn : ¬(b = o ∨ a < b) := by
      intro h'
      have hh : source o g b a = true := (source_active hb).mpr ⟨ha.resolve_left h,h'⟩
      rw [← eq] at hh
      simpa [h] using ((source_active ha).mp hh).2
    exact ⟨fun ht => hn (.inl ht), le_of_not_gt fun ht => hn (.inr ht)⟩
  by_cases h : i = o
  · by_cases h' : j = o
    · exact h.trans h'.symm
    exact False.elim ((prop j i hj hi he.symm h').1 h)
  have h' := prop i j hi hj he h
  exact le_antisymm (prop j i hj hi he.symm h'.1).2 h'.2

theorem source_injective (o : I) (g : I → Bool) : Function.Injective (source o g) := by
  intro i j h
  by_cases hi : i = o ∨ g i = true
  · by_cases hj : j = o ∨ g j = true
    · exact active_unique hi hj h
    push Not at hj
    exact (inactive_unique hj.1 (Bool.eq_false_iff.mpr hj.2) h.symm).symm
  push Not at hi
  exact inactive_unique hi.1 (Bool.eq_false_iff.mpr hi.2) h

end QGCT.Alignment
