module

public import QGCT.Gap.TourInsert

/-!
# Routing the selected arcs in a Hamiltonian cycle

Start with the pivot and a same-block predecessor. Insert each
processed vertex followed by its reserved successor directly
after the anchor for its block. The assignment of successors
needs no compatibility between different blocks.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

theorem Supply.partial (p : Supply C H u v t) (hu : u ∉ H) (hv : v ∉ H) (hne : u ≠ v)
    (hA : A ⊆ H) (hs : A ⊆ S) (ht : ∀ i ∈ A, t i ∈ S) (hus : u ∈ S) (hvs : v ∈ S)
    (hf : ∀ a, a ∉ H → a ∉ H.image t → a ∈ S) :
    ∃ σ, Routing C A S u v t σ := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨a,hc,h₁,h₂,h₃,h₄⟩ := p.anchor (C u)
    exact initial hus hvs hne (hf a h₁ h₂) h₃ h₄ hc t
  | @insert i A hi ih =>
    have hh : i ∈ H := hA (mem_insert_self _ _)
    obtain ⟨hti,htu,htv⟩ := p.fresh i hh
    have hti' : t i ≠ i := fun e => hti (e.symm ▸ hh)
    have hiu : i ≠ u := fun e => hu (e ▸ hh)
    have hiv : i ≠ v := fun e => hv (e ▸ hh)
    let W := (S.erase i).erase (t i)
    have haH : A ⊆ H := (subset_insert _ _).trans hA
    have ha : A ⊆ W := by
      intro j hj
      have hjt : j ≠ t i := fun he => hti (he ▸ haH hj)
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      exact mem_erase.mpr ⟨hjt,mem_erase.mpr ⟨hji,hs (mem_insert_of_mem hj)⟩⟩
    have hat : ∀ j ∈ A, t j ∈ W := by
      intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      have hti : t j ≠ i := fun he => (p.fresh _ (haH hj)).1 (he.symm ▸ hh)
      have hts : t j ≠ t i := fun he => hji (p.inj (haH hj) hh he)
      exact mem_erase.mpr ⟨hts,mem_erase.mpr ⟨hti,ht _ (mem_insert_of_mem hj)⟩⟩
    have hw : ∀ a, a ∉ H → a ∉ H.image t → a ∈ W := by
      intro a ha hb
      have h₁ : a ≠ i := fun e => ha (e.symm ▸ hh)
      have h₂ : a ≠ t i := fun e => hb (mem_image.mpr ⟨i,hh,e.symm⟩)
      exact mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hf a ha hb⟩⟩
    obtain ⟨τ,hτ⟩ := ih haH ha hat
      (mem_erase.mpr ⟨htu.symm,mem_erase.mpr ⟨hiu.symm,hus⟩⟩)
      (mem_erase.mpr ⟨htv.symm,mem_erase.mpr ⟨hiv.symm,hvs⟩⟩) hw
    obtain ⟨a,hc,h₁,h₂,h₃,_⟩ := p.anchor (C i)
    exact ⟨_,hτ.insert_pair (hs (mem_insert_self _ _)) hi (ht i (mem_insert_self _ _))
      (fun he => hti (haH he)) hti' (hw a h₁ h₂) (fun he => h₁ (haH he)) h₃ hiu htu hc
      (p.local_edge _ hh)⟩

theorem Supply.tour (p : Supply C H u v t) (hu : u ∉ H) (hv : v ∉ H) (hne : u ≠ v) :
    ∃ σ, Routing C H univ u v t σ :=
  p.partial hu hv hne Subset.rfl (subset_univ _) (fun _ _ => mem_univ _)
    (mem_univ _) (mem_univ _) (fun _ _ _ => mem_univ _)

theorem Routing.locality (p : Supply C H u v t) (h : Routing C H univ u v t σ)
    (hi : i ≠ u) (he : i ∈ insert u H ∨ σ i ∈ insert u H) :
    C i = C (σ i) := by
  rcases he with h₁|h₂
  · have h' := (mem_insert.mp h₁).resolve_left hi
    rw [h.assigned _ h']
    exact (p.local_edge _ h').symm
  exact h.enters _ h₂

end QGCT.Gap.Slices.Cut.Tour
