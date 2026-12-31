module

public import QGCT.Gap.LibraryAccess

/-!
# The dual of a computation confined to one library

Padding forces the rational potential to depend only on the
intersection with the library. After subtracting the empty
value and clearing denominators it is a locally valid price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {p : Pool n → ℚ}

theorem ignores (h : Feasible (padded U) p) (S : Pool n) : p (S ∩ U) = p S := by
  have h₁ := h (Batch.discard S (S ∩ U)) (mem_padded.mpr (.inr (.inl ⟨S,rfl⟩)))
  have h₂ := h (Batch.discard (S ∩ U) S) (mem_padded.mpr (.inr (.inr ⟨S,rfl⟩)))
  simp only [Batch.discard,load_single,Nat.cast_zero,add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

theorem restricted (h : Feasible (padded U) p) : Feasible (allowed U) p :=
  fun m hm => h m (mem_padded.mpr (.inl hm))

theorem free (h : Feasible (padded U) p) (hi : inputs n ⊆ U) : p (inputs n) ≤ p ∅ := by
  simpa [seed] using restricted h _ (seed_in hi)

theorem mono (h : Feasible (padded U) p) : Monotone p := by
  intro S T he
  have hh := restricted h _ (discard_in (show T ∩ U ⊆ U from Set.inter_subset_right)
    (Set.inter_subset_inter he Set.Subset.rfl : S ∩ U ⊆ T ∩ U))
  simpa [Batch.discard,ignores h] using hh

theorem square (h : Feasible (padded U) p) (S T : Pool n) :
    p (S ∪ T) + p (S ∩ T) ≤ p S + p T := by
  have hh := restricted h _ (exchange_in (show S ∩ U ⊆ U from Set.inter_subset_right)
    (show T ∩ U ⊆ U from Set.inter_subset_right))
  have he : (S ∩ U) ∩ (T ∩ U) = S ∩ T ∩ U := by ext; simp; tauto
  simp only [exchange,load_add,load_single,Nat.cast_zero,add_zero,he,
    ← Set.union_inter_distrib_right,ignores h] at hh
  exact hh

theorem step (h : Feasible (padded U) p) (hs : S ⊆ U) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    p (insert (applyGate o v) S) ≤ p S + 1 := by
  by_cases he : applyGate o v ∈ U
  · simpa [Batch.gate] using restricted h _ (gate_in hs o v hv he)
  rw [← ignores h (insert _ _),Set.insert_inter_of_notMem he,Set.inter_eq_self_of_subset_left hs]
  exact le_add_of_nonneg_right zero_le_one

theorem localize (h : Feasible (padded U) p) (hi : inputs n ⊆ U) :
    ∃ b : ℕ, 0 < b ∧ ∃ P : Local U b, ∀ S, (P.value S:ℝ)/b = ((p S-p ∅:ℚ):ℝ) := by
  obtain ⟨b,hb,w,hw⟩ := common_denominator (fun S => p S-p ∅)
    (fun S => sub_nonneg.mpr (mono h (Set.empty_subset S)))
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hm : Monotone w := by
    intro S T he
    apply Rat.natCast_le_natCast.mp
    rw [hw,hw]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (mono h he) le_rfl) hb'.le
  have hf : w (inputs n) = 0 := by
    apply Nat.cast_injective (R := ℚ)
    rw [hw,le_antisymm (free h hi) (mono h (Set.empty_subset _)),sub_self,mul_zero,Nat.cast_zero]
  have hu (S T : Pool n) : w (S ∪ T) + w (S ∩ T) ≤ w S + w T := by
    apply Rat.natCast_le_natCast.mp
    simp only [Nat.cast_add,hw]
    linarith only [mul_le_mul_of_nonneg_left (square h S T) hb'.le]
  have hg (S : Pool n) (hs : S ⊆ U) (o : Op)
      (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
      w (insert (applyGate o v) S) ≤ w S + b := by
    apply Rat.natCast_le_natCast.mp
    simp only [Nat.cast_add,hw]
    linarith only [mul_le_mul_of_nonneg_left (step h hs o v hv) hb'.le]
  refine ⟨b,hb,⟨w,hm,hf,hu,hg⟩,fun S => ?_⟩
  have hh : (w S:ℚ)/b = p S-p ∅ := by rw [hw,mul_div_cancel_left₀ _ hb'.ne']
  change (w S:ℝ)/b = _
  rw [← hh]
  push_cast
  rfl

end QGCT.Gap.Library
