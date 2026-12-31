module

public import QGCT.Gap.TupleCells

/-!
# Charging all terminal signals that become constant

Every gate with an output that becomes constant disappears
under the projection to live signals. The exact terminal
discount therefore allows a simultaneous unit charge for
every distinct required non-input signal of this kind.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


open Terminal (discount free)
open Cut (project)

variable {ρ : BitString m → BitString n} {E : Pool n} {U : Pool m}
  {A B : Multiset (Pool n)} {c : ℕ}

theorem standard (m : ℕ) : weightedRules (fun _ => 1) m = rules m := rfl

theorem simulate (hs : Cut.Simple ρ) (he : ∀ f ∈ E, ¬Cut.Live ρ f)
    (u : Move (Pool n)) (hu : u ∈ free E) :
    ∃ r ≤ u.cost, Run (rules m) (u.take.map (project ρ)) (u.give.map (project ρ)) r := by
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hu
  rcases (mem_rules _).mp hu' with rfl|⟨S,T,h,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,hv,rfl⟩
  · simp only [discount,seed,Multiset.map_singleton,Cut.project_empty]
    exact ⟨_,Nat.zero_le _,(seed_run m).trans (discard_run (Cut.project_inputs hs))⟩
  · simp only [discount,Batch.discard,Multiset.map_singleton]
    exact ⟨_,Nat.zero_le _,discard_run (Cut.project_mono ρ h)⟩
  · simp only [discount,exchange,Multiset.map_singleton,Multiset.map_add,Cut.project_union]
    have hi : project ρ (S ∩ T) ⊆ project ρ S ∩ project ρ T :=
      Set.subset_inter (Cut.project_mono _ Set.inter_subset_left)
        (Cut.project_mono _ Set.inter_subset_right)
    exact ⟨_,Nat.zero_le _,(exchange_run _ _).trans ((discard_run hi).left _)⟩
  simp only [discount,gate,Multiset.map_singleton,Terminal.single]
  by_cases hl : Cut.Live ρ (applyGate o v)
  · have hn : applyGate o v ∉ E := fun hh => he _ hh hl
    rw [Terminal.stable hn]
    obtain ⟨r,hr,hh⟩ := Cut.gate_savings (b:=0) (w:=fun _ => 1) ρ
      (Nat.zero_le _) (Nat.zero_le _) S o v hv
    refine ⟨r,by simp at hh ⊢; exact hh,?_⟩
    rwa [standard] at hr
  rw [Cut.project_dead hl]
  exact ⟨_,Nat.zero_le _,.refl _⟩

theorem project_run (hs : Cut.Simple ρ) (he : ∀ f ∈ E, ¬Cut.Live ρ f)
    (h : Run (free E) A B c) :
    ∃ r ≤ c, Run (rules m) (A.map (project ρ)) (B.map (project ρ)) r := by
  induction h with
  | refl => exact ⟨_,le_rfl,.refl _⟩
  | cons u hu Z _ ih =>
    obtain ⟨r,hr,hh⟩ := ih
    obtain ⟨s,hs,hg⟩ := simulate hs he u hu
    rw [Multiset.map_add] at hh ⊢
    exact ⟨_,Nat.add_le_add hs hr,(hg.right _).trans hh⟩

theorem dead_batch (hs : Cut.Simple ρ) (he : ∀ f ∈ E, ¬Cut.Live ρ f)
    (hi : Disjoint E (inputs n)) (ht : E ⊆ T) (hu : U ⊆ project ρ T) (N : ℕ) :
    batchCost U N + N*E.ncard ≤ batchCost T N := by
  obtain ⟨r,h,hc⟩ := Terminal.optimum hi ht N
  obtain ⟨s,hs,hr⟩ := project_run hs he h.1
  simp only [Multiset.map_nsmul,Multiset.map_singleton,Cut.project_empty] at hr
  rw [hc]
  exact Nat.add_le_add_right (((Lift.batch_mono hu N).trans
    (batchCost_le (produces_iff.mpr hr))).trans hs) _

end Cells

end QGCT.Gap.Tuple