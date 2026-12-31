module

public import QGCT.Spans.Weights

/-!
# A second sparse sample can insert a prescribed missing projection
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

open Restrictions

abbrev Pair (n : ℕ) := Trial n × Trial n

def merged (C : Code n) (R : Finset (BitString n)) (A : Finset (Fin n)) (z : Pair n) :=
  ∃ i, selected C R z.1 = {i} ∧ i ∉ selected C R z.2 ∧ insert i (selected C R z.2) = A

theorem unique_merge {z : Pair n} {A B : Finset (Fin n)}
    (ha : merged C R A z) (hb : merged C R B z) : A = B := by
  obtain ⟨i,hi,_,rfl⟩ := ha
  obtain ⟨j,hj,_,rfl⟩ := hb
  rw [singleton_inj.mp (hi.symm.trans hj)]

def two_draws (n : ℕ) (μ ν : Law Bool) :=
  joint (coins (Fin n) μ) (coins (Fin n) ν)

theorem insert_probability (μ ν : Law Bool) (hμ : μ.wt true = 4*ν.wt true)
    (hu : 4*ν.wt true ≤ 1) (hb : (outside C R).card*ν.wt true ≤ 1/16)
    {A : Finset (Fin n)} (ha : A ⊆ outside C R) (hn : A.Nonempty) :
    2 * (coins (Fin n) ν).prob (fun y => selected C R y = A) ≤
      (two_draws n μ ν).prob (merged C R A) := by
  obtain ⟨i,hi⟩ := hn
  let P := fun x => selected C R x = {i}
  let Q := fun y => selected C R y = A.erase i
  have hh (z : Pair n) (h : P z.1 ∧ Q z.2) : merged C R A z := by
    refine ⟨i,h.1,?_⟩
    rw [show selected C R z.2 = A.erase i from h.2]
    exact ⟨notMem_erase _ _,insert_erase hi⟩
  apply le_trans _ ((two_draws n μ ν).pr_le hh)
  rw [two_draws,pair_probability _ _ P Q]
  unfold P Q selected
  rw [trace_probability _ ha,trace_probability _ (singleton_subset_iff.mpr (ha hi)),
    trace_probability _ ((erase_subset i A).trans ha),card_singleton,card_erase_of_mem hi,hμ]
  exact compare_mass (ν.pos true) hu hb (card_pos.mpr ⟨i,hi⟩) (card_le_card ha)

theorem split_by_pattern {α β : Type*} [Fintype α] (μ : Law α) (s : Finset β)
    (f : α → β) (h : ∀ x, f x ∈ s) (v : β → ℝ) :
    μ.mean (fun x => v (f x)) = ∑ a ∈ s, v a * μ.prob (fun x => f x = a) := by
  simp only [Law.prob,← μ.scale]
  rw [← μ.sum s (fun i a => v i * (if f a = i then 1 else 0))]
  apply mean_congr
  intro x
  simp [h x]

end QGCT.Spans
