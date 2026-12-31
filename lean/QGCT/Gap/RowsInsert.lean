module

public import QGCT.Gap.TourPatch

/-!
# A fresh incoming arc for an old or a new vertex

Only rows are processed. An admissible successor may itself be
a previously processed vertex. This permits longer chains inside
a color class and frees more entries for exposure.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}

structure Order (C : Fin m → Fin k) (H S A : Finset (Fin m))
    (u v : Fin m) (σ : Perm (Fin m)) : Prop where
  cycle : σ ∈ cyclesOn S
  pivot : σ u = v
  internal : ∀ i ∈ H, C (σ i) = C i
  hits : ∀ i ∈ H, σ i ∈ A

theorem Order.count (h : Order C H S A u v σ) (g : Fin k) :
    (part C (H.image σ) g).card = (part C H g).card :=
  part_bijection σ.injective.injOn h.internal g

theorem Order.splice (h : Order C H (S.erase i) A u v σ)
    (hi : i ∈ S) (hn : i ∉ H) (hiu : i ≠ u)
    (hj : j ∈ A) (hs : j ∈ S.erase i) (hc : C j = C i)
    (hf : j ∉ H.image σ) (hjv : j ≠ v) :
    ∃ τ, Order C (insert i H) S A u v τ := by
  let a := σ.symm j
  have ha : a ∈ S.erase i := predecessor_inside h.cycle hs
  have hs' : σ a = j := σ.apply_symm_apply _
  have hau : u ≠ a := fun e => hjv (hs'.symm.trans (e ▸ h.pivot))
  have hah : a ∉ H := fun e => hf (mem_image.mpr ⟨a,e,hs'⟩)
  let τ := σ * swap a i
  have ht : τ i = j := by unfold τ; rw [Perm.mul_apply,swap_apply_right,hs']
  have he : ∀ x ∈ H, τ x = σ x := by
    intro x hx
    have h₁ : x ≠ a := fun e => hah (e ▸ hx)
    have h₂ : x ≠ i := fun e => hn (e ▸ hx)
    unfold τ; rw [Perm.mul_apply,swap_apply_of_ne_of_ne h₁ h₂]
  refine ⟨τ,extend_mem_cyclesOn h.cycle ha hi,?_,?_,?_⟩
  · unfold τ; rw [Perm.mul_apply,swap_apply_of_ne_of_ne hau hiu.symm,h.pivot]
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rwa [ht]
    rw [he _ hx]
    exact h.internal _ hx
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · rwa [ht]
  rw [he _ hx]
  exact h.hits _ hx

theorem Order.finish (h : Order C (H.erase v) (S.erase v) A u a σ)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (hun : u ∉ H)
    (ha : a ∈ A) (hc : C a = C v) :
    ∃ τ, Order C H S A u v τ := by
  let τ := σ * swap u v
  have ht : τ v = a := by
    unfold τ; rw [Perm.mul_apply,swap_apply_right,h.pivot]
  have he : ∀ x ∈ H, x ≠ v → τ x = σ x := by
    intro x hx hn
    have h₁ : x ≠ u := fun e => hun (e ▸ hx)
    unfold τ; rw [Perm.mul_apply,swap_apply_of_ne_of_ne h₁ hn]
  refine ⟨τ,extend_mem_cyclesOn h.cycle (mem_erase.mpr ⟨hne,hu⟩) hv,?_,?_,?_⟩
  · unfold τ; rw [Perm.mul_apply,swap_apply_left]
    exact (mem_cyclesOn.mp h.cycle).2 _ (notMem_erase _ _)
  · intro x hx
    by_cases h' : x = v
    · rwa [h',ht]
    rw [he _ hx h']
    exact h.internal _ (mem_erase.mpr ⟨h',hx⟩)
  intro x hx
  by_cases h' : x = v
  · rwa [h',ht]
  rw [he _ hx h']
  exact h.hits _ (mem_erase.mpr ⟨h',hx⟩)

end QGCT.Gap.Slices.Cut.Rows
