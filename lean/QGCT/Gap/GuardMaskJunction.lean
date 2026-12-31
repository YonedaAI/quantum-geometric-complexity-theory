module

public import QGCT.Gap.GuardXorExact

/-!
# Lower bounds from a partial direct sum

On disjoint coordinates, prescribe the XOR of two
functions except where both are true. Fixing a rejecting
row of one leaves the other intact. All essential inputs
of the fixed function are charged simultaneously.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



def junction (h : Wire n) (g : Wire r) : Tests (n+r) :=
  ⟨{x | h (front x) = false ∧ g (rear x) = false},
    {x | (h (front x) = true ∧ g (rear x) = false) ∨
      (h (front x) = false ∧ g (rear x) = true)}⟩

theorem both (hh : ¬Static h) (hg : ∃ x, g x = false) : Both (junction h g) := by
  obtain ⟨x,hx⟩ := hg
  obtain ⟨a,ha⟩ := nonstatic_values hh false
  obtain ⟨b,hb⟩ := nonstatic_values hh true
  exact ⟨⟨Fin.append a x,by simp [junction,ha,hx]⟩,⟨Fin.append b x,by simp [junction,hb,hx]⟩⟩

theorem first (hu : Passes (junction h g) u) {s : BitString r} (hs : g s = false) :
    u ∘ Xor.select n s = h := by
  funext a
  cases he : h a
  · exact hu.zero _ (by simp [junction,Xor.select,he,hs])
  exact hu.one _ (by simp [junction,Xor.select,he,hs])

theorem second (hu : Passes (junction h g) u) {s : BitString n} (hs : h s = false)
    (x : BitString r) : u (Fin.append s x) = g x := by
  cases he : g x
  · exact hu.zero _ (by simp [junction,he,hs])
  exact hu.one _ (by simp [junction,he,hs])

theorem select_simple (n : ℕ) (s : BitString r) : Cut.Simple (Xor.select n s) := by
  intro i hi
  cases i using Fin.addCases with
  | left i => exact ⟨i,by simp [Xor.select]⟩
  | right i => exact (hi ⟨s i,by funext x; simp [Xor.select]⟩).elim

theorem select_pinned (n : ℕ) (s : BitString r) (i : Fin r) :
    Cut.Pinned (Xor.select n s) (Fin.natAdd n i) :=
  fun he => he ⟨s i,by funext x; simp [Xor.select]⟩

theorem appended (a : BitString n) (x : BitString r) (i : Fin r) :
    Function.update (Fin.append a x) (Fin.natAdd n i) (!(Fin.append a x (Fin.natAdd n i))) =
      Fin.append a (Function.update x i (!(x i))) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have h : j.castAdd r ≠ Fin.natAdd n i := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [Function.update_of_ne h]
  | right j =>
    by_cases h : j = i
    · subst j
      simp
    have hne : Fin.natAdd n j ≠ Fin.natAdd n i := fun he => h (Fin.natAdd_injective r n he)
    simp [Function.update_of_ne hne,Function.update_of_ne h]

theorem support (hu : Passes (junction h g) u) (hh : ¬Static h) {i : Fin r}
    (hi : Support.Uses g i) : Support.Uses u (Fin.natAdd n i) := by
  obtain ⟨a,ha⟩ := nonstatic_values hh false
  obtain ⟨x,hx⟩ := hi
  exact ⟨Fin.append a x,by rw [appended,second hu ha,second hu ha]; exact hx⟩

theorem charged (hu : Passes (junction h g) u) (hh : ¬Static h) {s : BitString r}
    (hl : Cut.Live (Xor.select n s) u) :
    (Support.support g).card ≤ (Cut.paid (Xor.select n s) {u}).card := by
  rw [← card_image_of_injective _ (Fin.natAdd_injective n (m:=r))]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact Cut.charge (select_pinned _ _ _) (Set.mem_singleton _)
    (support hu hh (Support.mem_support.mp hi)) hl

theorem partial_lower (hu : Passes (junction h g) u) (hh : ¬Static h)
    (hg : ∃ x, g x = false) :
    poolCost {h} + (Support.support g).card ≤ poolCost {u} := by
  obtain ⟨s,hs⟩ := hg
  have hl : Cut.Live (Xor.select n s) u := by
    rintro ⟨b,hb⟩
    rw [first hu hs] at hb
    exact hh ⟨b,hb⟩
  have h₀ := Cut.ordinary (select_simple n s) ({u} : Pool _)
  rw [Cut.project_singleton hl,first hu hs] at h₀
  exact (Nat.add_le_add_left (charged hu hh hl) _).trans h₀

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
