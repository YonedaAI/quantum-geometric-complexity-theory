module

public import QGCT.Gap.TupleBundleRead

/-!
# All 2k−d discarded bits are paid

Set every enable bit to true, retain one selector per old
column and switch off all remaining labels. Every discarded
bit is essential before this restriction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


variable {ρ : Fin d → Fin k} {X : BitString (n+k+(k+1))}

theorem project_simple (n : ℕ) (π : Fin k → Fin d) (ρ : Fin d → Fin k) :
    Cut.Simple (project n π ρ) := by
  intro i hi
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left i => exact ⟨i.castAdd (d+1),fun x => by simp [project,pin,feed,trim]⟩
    | right i => exact (hi ⟨true,funext fun x => by simp [project,pin,feed]⟩).elim
  | right i =>
    cases i using Fin.cases with
    | zero => exact ⟨Fin.natAdd n 0,fun x => by simp [project,pin,mask]⟩
    | succ i =>
      by_cases h : ρ (π i) = i
      · exact ⟨Fin.natAdd n (π i).succ,fun x => by simp [project,pin,mask,h]⟩
      exact (hi ⟨false,funext fun x => by simp [project,pin,mask,h]⟩).elim

def redundant (ρ : Fin d → Fin k) := (univ : Finset (Fin k)) \ univ.image ρ

theorem redundant_card (hρ : Function.Injective ρ) : (redundant ρ).card = k-d := by
  rw [redundant,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hρ]
  simp

theorem pinned_label (n : ℕ) (π : Fin k → Fin d) (h : i ∈ redundant ρ) :
    Cut.Pinned (project n π ρ) (Fin.natAdd (n+k) i.succ) := by
  have hn : ρ (π i) ≠ i := fun he => (mem_sdiff.mp h).2 (mem_image.mpr ⟨_,mem_univ _,he⟩)
  exact fun hh => hh ⟨false,funext fun x => by simp [project,pin,mask,hn]⟩

theorem live_read (v : Fin d → BooleanFunction n) (hρ : Function.RightInverse ρ π) :
    Cut.Live (project n π ρ) (mux (guard v π)) := by
  rintro ⟨b,h⟩
  apply Indicator.nonconstant v
  have hh : mux (guard v π) ∘ project n π ρ = mux v := by
    rw [← factor]
    exact funext fun x => congrArg (mux v) (restore n hρ x)
  exact ⟨b,hh.symm.trans h⟩

theorem paid_read (hv : ∀ i, ¬ Static (v i)) (hρ : Function.RightInverse ρ π) :
    2*k-d ≤ (Cut.paid (project n π ρ) {mux (guard v π)}).card := by
  let I := (univ : Finset (Fin k)).image (Fin.natAdd n)
  let J := (redundant ρ).image Fin.succ
  let K := (I.disjSum J).image finSumFinEquiv
  have hm : K ⊆ Cut.paid (project n π ρ) {mux (guard v π)} := by
    intro j hj
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    cases j with
    | inl j =>
      obtain ⟨i,_,rfl⟩ := mem_image.mp (show j ∈ I by simpa using hj')
      have hu : Fin.natAdd n i ∈ Indicator.domain (guard v π) :=
        mem_filter.mpr ⟨mem_univ _,i,uses hv _ _⟩
      apply Cut.charge _ (Set.mem_singleton _) (Indicator.data_uses hu) (live_read v hρ)
      exact fun h => h ⟨true,funext fun x => by simp [project,pin,feed]⟩
    | inr j =>
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (show j ∈ J by simpa using hj')
      exact Cut.charge (pinned_label n π hi) (Set.mem_singleton _)
        (Indicator.uses (nonconstant hv π) i.succ) (live_read v hρ)
  have hh : Function.Injective (Fin.natAdd n : Fin k → Fin (n+k)) := by
    intro i j he
    have he' := congrArg Fin.val he
    change n+i.val = n+j.val at he'
    omega
  have hle : d ≤ k := by simpa using Fintype.card_le_of_injective ρ hρ.leftInverse.injective
  have he : K.card = 2*k-d := by
    rw [show K = (I.disjSum J).image finSumFinEquiv from rfl,
      card_image_of_injective _ finSumFinEquiv.injective,card_disjSum]
    unfold I J
    rw [card_image_of_injective _ hh,card_univ,Fintype.card_fin,card_image_of_injective _
      (Fin.succ_injective k),redundant_card hρ.leftInverse.injective]
    omega
  exact he ▸ card_le_card hm

end Bundle

end QGCT.Gap.Tuple