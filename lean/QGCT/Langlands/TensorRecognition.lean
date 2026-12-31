module

public import QGCT.Langlands.CycleCharacter
public import QGCT.GeometricComplexity.TraceThreshold

/-!
# Sharp recognition by tensor characters of bounded cycle length

The number of tensor factors can be arbitrarily large. The relevant
parameter is the length of the longest cycle allowed in a trace test.
This follows from the character formula for arbitrary permutations and
the realization of every nonempty matrix word by a single cycle.
-/

@[expose] public section

set_option autoImplicit false

open Matrix QGCT.GeometricComplexity

namespace QGCT.Langlands

variable {I X R L : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]

theorem cycleLength_le_card [Fintype I] {σ : Equiv.Perm I} (q : Cycles σ) :
    cycleLength q ≤ Fintype.card I := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (slot_injective q)

/-- The trace of a single cycle reads a nonempty matrix word. -/
theorem trace_rotation_word (A : L → Matrix X X R) (w : List L) (hw : 0 < w.length) :
    (twistedTensor (finRotate w.length) (A ∘ w.get)).trace = (wordOperator A w).trace := by
  rw [trace_twistedTensor_rotate_pos hw, ← List.map_ofFn, List.ofFn_get]
  rfl

/-- Labels may repeat arbitrarily on different slots. There is no upper
bound on the number of slots, only on lengths of their permutation cycles. -/
def BoundedCycleAgreement (k : ℕ) (A B : L → Matrix X X R) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∀ q : Cycles σ, cycleLength q ≤ k) →
    ∀ labels : Fin n → L,
      (twistedTensor σ (A ∘ labels)).trace = (twistedTensor σ (B ∘ labels)).trace

/-- A product of arbitrarily many short cycles is determined by short words. -/
theorem trace_twistedTensor_eq_of_short_traces [Fintype I] [DecidableEq I] {k : ℕ}
    {A B : L → Matrix X X R} (h : TracesAgreeThrough k A B)
    (σ : Equiv.Perm I) (hs : ∀ q : Cycles σ, cycleLength q ≤ k) (labels : I → L) :
    (twistedTensor σ (A ∘ labels)).trace = (twistedTensor σ (B ∘ labels)).trace := by
  classical
  rw [trace_twistedTensor_cycles, trace_twistedTensor_cycles]
  apply Finset.prod_congr rfl
  intro q _
  have he := h (List.ofFn (labels ∘ slot q)) (by simpa using hs q)
  rw [wordOperator, wordOperator, List.map_ofFn, List.map_ofFn] at he
  exact he

/-- Exact equivalence, for general matrices, of two sets of tests. -/
theorem boundedCycleAgreement_iff (A B : L → Matrix X X R) (k : ℕ) :
    BoundedCycleAgreement k A B ↔ TracesAgreeThrough k A B := by
  constructor
  · intro h w hw
    by_cases hempty : w = []
    · simp [hempty]
    have hpos := List.length_pos_iff.mpr hempty
    rw [← trace_rotation_word A w hpos, ← trace_rotation_word B w hpos]
    apply h
    intro q
    have hle := cycleLength_le_card q
    rw [Fintype.card_fin] at hle
    exact hle.trans hw
  · intro h n σ hs labels
    exact trace_twistedTensor_eq_of_short_traces h σ hs labels

/-- Below the sharp threshold the twisted traces determine the entire
projector family up to one copy-preserving change of basis. -/
theorem boundedCycleAgreement_iff_copyConjugate [CharZero R]
    (f g : X → L → Bool) (k : ℕ) (hsize : Fintype.card X < 2 ^ k) :
    BoundedCycleAgreement k (projectors R f) (projectors R g) ↔
      CopyConjugate (projectors R f) (projectors R g) :=
  (boundedCycleAgreement_iff _ _ _).trans (short_traces_iff_copyConjugate f g k hsize)

/-- At and above the threshold there are inequivalent families, even under
unrestricted simultaneous GL conjugacy, passing every such tensor test. -/
theorem exists_bounded_cycle_collision [CharZero R] [IsDomain R]
    (k : ℕ) (hsize : 2 ^ k ≤ Fintype.card X) :
    ∃ f g : X → Option (Fin k) → Bool,
      BoundedCycleAgreement k (projectors R f) (projectors R g) ∧
      ¬ ∃ u : GL X R, Intertwines u (projectors R f) (projectors R g) := by
  obtain ⟨f, g, he, hne⟩ := exists_short_trace_collision (R := R) k hsize
  exact ⟨f, g, (boundedCycleAgreement_iff _ _ _).mpr he, hne⟩

/-- The dimension threshold is necessary even for just `k + 1` labels. -/
theorem universal_bounded_cycle_recognition_iff [CharZero R] [IsDomain R] (k : ℕ) :
    (∀ f g : X → Option (Fin k) → Bool,
      BoundedCycleAgreement k (projectors R f) (projectors R g) →
        CopyConjugate (projectors R f) (projectors R g)) ↔ Fintype.card X < 2 ^ k := by
  simp only [boundedCycleAgreement_iff]
  exact universal_short_trace_recognition_iff k

end QGCT.Langlands
