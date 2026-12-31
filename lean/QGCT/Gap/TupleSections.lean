module

public import QGCT.Gap.TupleIndicatorPool

/-!
# Ordinary sections on one common subcube orientation

The old data coordinates occupy the same fixed positions
for every recovered output. All other coordinates are set
to constants, depending on the requested output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Indicator

open PairTests.Isolation
open Slices.Lift (Post)

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}


def SectionsAt (S : Pool n) (g : BooleanFunction m) (e : Fin n ↪ Fin m) :=
  ∀ f ∈ S, ∃ ρ : BitString n → BitString m,
    g ∘ ρ = f ∧ (∀ i x, ρ x (e i) = x i) ∧
    ∀ j, j ∉ Set.range e → ∃ a, ∀ x, ρ x j = a

theorem raw_sections (S : Pool n) :
    ∃ e, SectionsAt S (read S) e := by
  let e : Fin n ↪ Fin (n+(cells S+1)) := ⟨Fin.castAdd _,fun _ _ h => Fin.ext (congrArg (@Fin.val (n+(cells S+1))) h)⟩
  refine ⟨e,fun f hf => ?_⟩
  obtain ⟨w,hw⟩ := coface hf
  refine ⟨pin n w,hw,fun i x => Fin.append_left _ _ _,?_⟩
  intro j hj
  cases j using Fin.addCases with
  | left i => exact (hj ⟨i,rfl⟩).elim
  | right i => exact ⟨w i,fun x => Fin.append_right _ _ _⟩

theorem chain_sections {g : BooleanFunction m} (h : ∃ e, SectionsAt S g e) (r : ℕ) :
    ∃ e, SectionsAt S (chain g r) e := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨e,he⟩ := ih
    let a := PairTests.Isolation.next (m+7*r)
    let e' : Fin n ↪ Fin (m+7*r+7) :=
      ⟨fun i => a (.inr (e i)),fun _ _ hu => e.injective (Sum.inr.inj (a.injective hu))⟩
    refine ⟨e',fun f hf => ?_⟩
    obtain ⟨ρ,hρ,hx,hb⟩ := he f hf
    refine ⟨fun x => install a (PairTests.ground 7) (ρ x),?_,?_,?_⟩
    · funext x
      change joined a (chain g r) _ = f x
      rw [joined_eq,show seven (PairTests.ground 7) = false by decide,Bool.false_or]
      exact congrFun hρ x
    · intro i x
      exact (install_right a _ _ (e i)).trans (hx i x)
    intro j hj
    obtain ⟨w,rfl⟩ := a.surjective j
    cases w with
    | inl w => exact ⟨_,fun x => install_left _ _ _ _⟩
    | inr w =>
      have hl : w ∉ Set.range e := by
        rintro ⟨i,rfl⟩
        exact hj ⟨i,rfl⟩
      obtain ⟨b,hb⟩ := hb w hl
      exact ⟨b,fun x => (install_right a _ _ w).trans (hb x)⟩

theorem sections (S : Pool n) : ∃ e, SectionsAt S (result S) e :=
  chain_sections (raw_sections S) (3*lost S)

end Indicator

end QGCT.Gap.Tuple
