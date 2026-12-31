module

public import QGCT.Gap.SupportPrice

/-!
# Actual prices control all coordinates used by non-input outputs

Each requested nonprojection can have only one essential coordinate
outside the coverage set. Count these remaining coordinates using the
independent price which charges one per distinct non-input wire.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Balance

variable {n : ℕ} {S : Pool n} {f : BooleanFunction n} {i j : Fin n}

theorem unique_uncovered (hf : f ∈ S) (hi : Uses f i) (hj : Uses f j)
    (h₁ : i ∉ covered S) (h₂ : j ∉ covered S) : i = j := by
  rcases lt_trichotomy i j with he | he | he
  · exact (h₂ (cover hf hj hi he)).elim
  · exact he
  exact (h₁ (cover hf hi hj he)).elim

theorem support_le (hf : f ∈ S) : (support f).card - 1 ≤ (covered S).card := by
  have hl : (support f \ covered S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hu,h₁⟩ := mem_sdiff.mp hi
    obtain ⟨hv,h₂⟩ := mem_sdiff.mp hj
    exact unique_uncovered hf (mem_support.mp hu) (mem_support.mp hv) h₁ h₂
  have hu := card_le_card_sdiff_add_card (s := support f) (t := covered S)
  omega

theorem essential_lower (hf : FourCube.UsesEveryBit f) (N : ℕ) :
    N*(n-1) + inversionCost {f} N ≤ batchCost {f} N := by
  have he : support f = univ := eq_univ_of_forall fun i => mem_support.mpr (hf i)
  have hl := support_le (Set.mem_singleton f)
  rw [he,card_univ,Fintype.card_fin] at hl
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left N hl) _).trans (with_inversions _ _)

def live (S : Pool n) : Finset (Fin n) :=
  univ.filter fun i => ∃ f ∈ paid S, Uses f i

theorem mem_live : i ∈ live S ↔ ∃ f ∈ paid S, Uses f i := by simp [live]

theorem live_le (S : Pool n) : (live S).card ≤ (paid S).card + (covered S).card := by
  let U := live S \ covered S
  have h (i : U) : ∃ f : ↥(paid S), Uses f.val i.val := by
    obtain ⟨f,hf,hu⟩ := mem_live.mp (mem_sdiff.mp i.property).1
    exact ⟨⟨f,hf⟩,hu⟩
  choose v hv using h
  have hi : Function.Injective v := by
    intro i j he
    have hi := hv i
    rw [he] at hi
    exact Subtype.ext (unique_uncovered ((mem_paid _ _).mp (v j).property).1 hi (hv j)
      (mem_sdiff.mp i.property).2 (mem_sdiff.mp j.property).2)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card_of_injective hi) _)

theorem live_batch (S : Pool n) (N : ℕ) :
    N*(live S).card ≤ 2*batchCost S N := by
  have hp : N*(paid S).card ≤ batchCost S N := by
    simpa only [Lift.countPrice,mul_one] using
      price_le_batch (Lift.countPrice n) Nat.one_pos S N
  have hu := Nat.mul_le_mul_left N (live_le S)
  rw [Nat.mul_add] at hu
  have hh := coverage_le S N
  omega

theorem nonfree (hs : ¬ S ⊆ inputs n) (N : ℕ) : N ≤ batchCost S N := by
  simpa only [unitPrice,hs,ite_false,mul_one] using
    price_le_batch (unitPrice n) Nat.one_pos S N

def arity (S : Pool n) := max 2 (live S).card

theorem arity_pos (S : Pool n) : 2 ≤ arity S := le_max_left _ _

theorem arity_le (S : Pool n) : arity S ≤ n+2 := by
  have hl := card_le_univ (live S)
  rw [Fintype.card_fin] at hl
  unfold arity
  omega

theorem arity_batch (hs : ¬ S ⊆ inputs n) (N : ℕ) :
    N*arity S ≤ 2*batchCost S N := by
  have hu := live_batch S N
  have hv := nonfree hs N
  unfold arity
  rcases le_total 2 (live S).card with he | he
  · rw [max_eq_right he]; exact hu
  rw [max_eq_left he]; omega

end QGCT.Gap.Slices.Support
