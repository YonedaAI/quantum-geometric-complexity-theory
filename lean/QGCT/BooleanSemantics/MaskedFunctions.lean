module

public import QGCT.BooleanSemantics.BalancedFunctions
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Tactic.Ring

/-!
# Balanced hardness after masking by several parity bits

Prepending `r` XOR bits turns any Boolean table into a balanced table if
`r > 0`. All of those bits may be set to zero with a single shared constant.
Consequently one hard table works for every choice of the number of mask bits.
For the all-false starting table the result is parity on those bits alone.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Cslib Cslib.Circuits Finset
open Cslib.Circuits.Boolean (interpretation signature)

variable {n : ℕ}

/-- Iterating the balanced lift prepends one parity bit per step. -/
def maskParity (f : BooleanFunction n) : (r : ℕ) → BooleanFunction (n + r)
  | 0 => f
  | r + 1 => balancedLift (maskParity f r)

@[simp] theorem maskParity_step (f : BooleanFunction n) (r : ℕ) :
    maskParity f (r + 1) = balancedLift (maskParity f r) := rfl

theorem maskParity_balanced (f : BooleanFunction n) (r : ℕ) :
    IsBalancedTable (maskParity f (r + 1)) :=
  balancedLift_balanced _

/-- Every additional mask bit costs at most four gates. -/
theorem balancedLift_complexity_le (f : BooleanFunction n) :
    complexity interpretation (single (balancedLift f)) ≤
      complexity interpretation (single f) + 4 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  have htail : Synthesis interpretation (inputs (n + 1)) {f ∘ Fin.tail} c.size := by
    have hmem (i : Fin n) : (fun x : BitString (n + 1) => x i.succ) ∈ inputs (n + 1) :=
      ⟨i.succ, rfl⟩
    apply (Synthesis.circuit (I := interpretation) c _ hmem).mono Set.Subset.rfl _ (le_refl _)
    refine Set.singleton_subset_iff.mpr ⟨0, funext fun x => ?_⟩
    exact congrFun (hc (Fin.tail x)) 0
  have h₀ : firstBit n ∈ inputs (n + 1) ∪ ({f ∘ Fin.tail} : Set (BooleanFunction (n + 1))) :=
    Set.mem_union_left _ ⟨0, rfl⟩
  have h₁ : f ∘ Fin.tail ∈ inputs (n + 1) ∪ ({f ∘ Fin.tail} : Set (BooleanFunction (n + 1))) :=
    Set.mem_union_right _ rfl
  have h := htail.trans ((Synthesis.of_mem h₀).xor (Synthesis.of_mem h₁))
  rw [← hs]
  exact h.complexity_le

theorem easy_mask_complexity (n d : ℕ) :
    complexity interpretation (single (maskParity (fun _ : BitString n => false) (d + 1))) ≤
      4 * d := by
  induction d with
  | zero =>
    have he : maskParity (fun _ : BitString n => false) 1 = firstBit n := by
      funext x
      simp [maskParity, balancedLift, firstBit]
    rw [he, firstBit_complexity]
  | succ d ih =>
    exact (balancedLift_complexity_le _).trans (by rw [Nat.mul_succ]; exact Nat.add_le_add_right ih _)

/-- An arbitrary number of shared zero inputs. -/
def zeroPrefix (x : BitString n) : (r : ℕ) → BitString (n + r)
  | 0 => x
  | r + 1 => Fin.cons false (zeroPrefix x r)

@[simp] theorem maskParity_zeroPrefix (f : BooleanFunction n) (x : BitString n) (r : ℕ) :
    maskParity f r (zeroPrefix x r) = f x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [maskParity_step, zeroPrefix, balancedLift_cons, Bool.false_xor, ih]

theorem maskParity_injective (r : ℕ) : Function.Injective (fun f : BooleanFunction n =>
    maskParity f r) := by
  intro f g h
  funext x
  simpa using congrFun h (zeroPrefix x r)

private theorem zeroPrefix_wire (r : ℕ) (i : Fin (n + r)) :
    (fun x : BitString n => zeroPrefix x r i) ∈
      inputs n ∪ ({fun _ => false} : Set (BooleanFunction n)) := by
  induction r with
  | zero => exact Set.mem_union_left _ ⟨i, rfl⟩
  | succ r ih =>
    cases i using Fin.cases with
    | zero => exact Set.mem_union_right _ rfl
    | succ i => simpa only [zeroPrefix, Fin.cons_succ] using ih i

/-- Restriction to the zero prefix uses one gate regardless of how many
mask bits were added. -/
theorem complexity_le_maskParity_add_one (f : BooleanFunction n) (r : ℕ) :
    complexity interpretation (single f) ≤
      complexity interpretation (single (maskParity f r)) + 1 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single (maskParity f r))
  let g (i : Fin (n + r)) : BooleanFunction n := fun x => zeroPrefix x r i
  have hmem : {f} ⊆ Set.range (fun j x => c.eval interpretation (fun i => g i x) j) := by
    refine Set.singleton_subset_iff.mpr ⟨0, funext fun x => ?_⟩
    change c.eval interpretation (zeroPrefix x r) 0 = _
    rw [hc, single_apply, maskParity_zeroPrefix]
  have h := (Synthesis.const (s := inputs n) false).trans
    ((Synthesis.circuit (I := interpretation) c g (zeroPrefix_wire r)).mono
      Set.Subset.rfl hmem (le_refl _))
  simpa only [hs, Nat.add_comm] using h.complexity_le

/-- A single hard base table suffices uniformly in the number of added bits. -/
theorem exists_hard_all_masks (hn : 6 ≤ n) :
    ∃ f : BooleanFunction n, ∀ r,
      2 ^ n / (4 * n) ≤ complexity interpretation (single (maskParity f r)) := by
  let F (f : BooleanFunction n) : BooleanFunction (n + 1) := f ∘ Fin.tail
  have hinj : Function.Injective F := by
    intro f g h
    funext x
    simpa only [F, Function.comp_apply, Fin.tail_cons] using congrFun h (Fin.cons false x)
  have hcard := card_small_dags_lt hn
  have hF : (Set.range F).ncard = 2 ^ (2 ^ n) := by
    rw [Set.ncard_range_of_injective hinj]
    simp [BooleanFunction, BitString, Nat.card_eq_fintype_card]
  rw [← hF] at hcard
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Set.not_subset.mp (fun h => (not_le_of_gt hcard) (Set.ncard_mono h))
  have hhard : 2 ^ n / (4 * n) < complexity interpretation (single f) := by
    refine lt_of_not_ge fun hs => hf ?_
    obtain ⟨c, hc, he⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
    refine Boolean.mem_computableFunctions.mpr ⟨c.mapInputs Fin.succ, ?_, he.trans_le hs⟩
    intro x
    rw [Circuit.eval_mapInputs]
    exact hc (Fin.tail x)
  exact ⟨f, fun r => by have := complexity_le_maskParity_add_one f r; omega⟩

/-- The same uniform statement with the asymptotically sharper Shannon budget. -/
theorem eventually_hard_all_masks :
    ∃ N, ∀ n ≥ N, ∃ f : BooleanFunction n, ∀ r,
      2 ^ n / (n : ℝ) < (complexity interpretation (single (maskParity f r)) : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := Boolean.Shannon.lt_complexity
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := hN n hn
  refine ⟨f, fun r => hf.trans_le ?_⟩
  exact_mod_cast complexity_le_maskParity_add_one f r

end QGCT.BooleanSemantics
