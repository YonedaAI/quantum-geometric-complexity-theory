module

public import QGCT.Gap.TupleProbe

/-!
# Paying once per new nonconstant section

All sections with the same old truth table can share a gate,
regardless of the number of addresses at which they occur.
A controlling constant can create no new nonconstant section.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}


def Direct (S : Pool n) (f : BooleanFunction n) :=
  ∃ o, ∃ w : Fin (signature.Arity o) → BooleanFunction n,
    (∀ i, w i ∈ S) ∧ applyGate o w = f

theorem Direct.enlarge (h : Direct S f) (hST : S ⊆ T) : Direct T f := by
  obtain ⟨o,w,hw,rfl⟩ := h
  exact ⟨o,w,fun i => hST (hw i),rfl⟩

theorem Direct.run (h : Direct S f) : Run (rules n) {S} {insert f S} 1 := by
  obtain ⟨o,w,hw,rfl⟩ := h
  exact gate_run _ _ _ hw

theorem accumulate (S : Pool n) (Y : Finset (BooleanFunction n))
    (h : ∀ f ∈ Y, Direct S f) : Run (rules n) {S} {(Y : Pool n) ∪ S} Y.card := by
  induction Y using Finset.induction_on with
  | empty => simpa using (Run.refl (R:=rules n) ({S} : Multiset (Pool n)))
  | @insert f Y hf ih =>
    rw [coe_insert,Set.insert_union,card_insert_of_notMem hf]
    exact (ih (fun g hg => h g (mem_insert_of_mem hg))).trans
      ((h f (mem_insert_self _ _)).enlarge Set.subset_union_right).run

theorem realize_new (hST : S ⊆ T) (h : ∀ f ∈ T, f ∉ S → Direct S f) :
    Run (rules n) {S} {T} (T.ncard - S.ncard) := by
  have hh := accumulate S (T \ S).toFinset (fun f hf =>
    h f (Set.mem_toFinset.mp hf).1 (Set.mem_toFinset.mp hf).2)
  rw [Set.coe_toFinset,Set.sdiff_union_of_subset hST,← Set.ncard_eq_toFinset_card',
    Set.ncard_sdiff hST] at hh
  exact hh

variable {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}
  {ρ : BitString n → BitString (n+(k+1))}

theorem live_parents (hw : ∀ i, w i ∈ U) (hl : Cut.Live ρ (applyGate o w))
    (hn : applyGate o w ∘ ρ ∉ Cut.project ρ U) :
    ∀ i, Cut.Live ρ (w i) := by
  cases o with
  | const a => exact (hl ⟨a,rfl⟩).elim
  | not => intro i; fin_cases i; exact Cut.live_neg hl
  | and =>
    intro i
    by_contra h
    apply hn
    fin_cases i
    · exact Cut.collapse Bool.and (by decide) h (hw 1) hl
    have he : applyGate .and w = (fun x => w 1 x && w 0 x) := funext fun _ => Bool.and_comm _ _
    rw [he] at hl ⊢
    exact Cut.collapse Bool.and (by decide) h (hw 0) hl
  | or =>
    intro i
    by_contra h
    apply hn
    fin_cases i
    · exact Cut.collapse Bool.or (by decide) h (hw 1) hl
    have he : applyGate .or w = (fun x => w 1 x || w 0 x) := funext fun _ => Bool.or_comm _ _
    rw [he] at hl ⊢
    exact Cut.collapse Bool.or (by decide) h (hw 0) hl

theorem images_step (hw : ∀ i, w i ∈ U) :
    Run (rules n) {images U} {images (insert (applyGate o w) U)}
      ((images (insert (applyGate o w) U)).ncard - (images U).ncard) := by
  apply realize_new (images_mono (Set.subset_insert _ _))
  rintro _ ⟨i,z,hz,hl,rfl⟩ hn
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · have hh := live_parents hw hl (fun he => hn ⟨i,he⟩)
    exact ⟨o,fun j => w j ∘ pin n (mark i),fun j => ⟨i,Cut.projection (hw j) (hh j)⟩,rfl⟩
  exact (hn ⟨i,Cut.projection hz hl⟩).elim

end Probe

end QGCT.Gap.Tuple
