module

public import QGCT.Alignment.Active
public import QGCT.Langlands.ArithmeticWalsh

/-!
# Dual trace pairing selects exactly one witness
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Pairing

open Langlands.Arithmetic Alignment
variable {I : Type*} [LinearOrder I] [Fintype I] {o i j : I} {g : I → Bool}

/-- Remove the empty row before pairing with the original verifier. -/
def rows (o : I) : Finset I := univ.erase o

@[simp] theorem in_rows : i ∈ rows o ↔ i ≠ o := by simp [rows]

def matched (o : I) (g : I → Bool) : Finset I :=
  (rows o).filter fun i => g = reference o g i

def answer (g : I → Bool) : ℕ := if ∃ i, g i = true then 1 else 0

theorem unique_row (ho : g o = false) (i : I) :
    g = reference o g i ↔ shuffle ho o = i := by
  have hw := matches_row ho o
  rw [source_root] at hw
  exact ⟨fun h => reference_injective _ _ (hw.symm.trans h), fun h => by rwa [h] at hw⟩

theorem matched_eq (ho : g o = false) :
    matched o g = if ∃ i, g i = true then {shuffle ho o} else ∅ := by
  ext i
  rw [matched, mem_filter, in_rows, unique_row ho]
  split_ifs with h
  · rw [mem_singleton]
    exact ⟨fun x => x.2.symm,fun he => ⟨he ▸ (decision ho).mpr h, he.symm⟩⟩
  · have hfix := not_ne_iff.mp (mt (decision ho).mp h)
    simp [hfix, eq_comm]

theorem card_matched (ho : g o = false) :
    (matched o g).card = answer g := by
  rw [matched_eq ho]
  unfold answer
  split <;> simp

/-- The paired character on the group of all subsets of the coordinates.
Signs are real so each dual character equals the character itself. -/
def tracePair (o : I) (g : I → Bool) (S : Finset I) : ℂ :=
  walsh g S * ∑ i ∈ rows o, walsh (reference o g i) S

theorem average (ho : g o = false) :
    ∑ S ∈ (univ : Finset I).powerset, tracePair o g S =
      (2 : ℂ) ^ Fintype.card I * (answer g : ℂ) := by
  simp only [tracePair, mul_sum]
  rw [sum_comm, ← card_matched ho]
  simp only [walsh_orthogonality, mem_univ, forall_const, card_univ, ← funext_iff]
  rw [← sum_filter, matched, sum_const, nsmul_eq_mul, mul_comm]
end QGCT.Pairing
