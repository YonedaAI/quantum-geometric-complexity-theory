module

public import QGCT.Gap.TourSupply

/-!
# Insertion of two adjacent vertices into a cycle

All assigned vertices use their designated successors. Each
incoming arc to such a vertex or to the current pivot stays
within one block. The selected pivot arc crosses blocks.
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

structure Routing (C : Fin m → Fin k) (H S : Finset (Fin m))
    (u v : Fin m) (t : Fin m → Fin m) (σ : Perm (Fin m)) : Prop where
  cycle : σ ∈ cyclesOn S
  pivot : σ u = v
  assigned : ∀ i ∈ H, σ i = t i
  enters : ∀ i, σ i ∈ insert u H → C i = C (σ i)

theorem initial (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (ha : a ∈ S) (hau : a ≠ u) (hav : a ≠ v) (hc : C a = C u) (t : Fin m → Fin m) :
    ∃ σ, Routing C ∅ S u v t σ := by
  obtain ⟨τ,hτ,he⟩ := arc_exists (mem_erase.mpr ⟨hau,ha⟩) (mem_erase.mpr ⟨huv.symm,hv⟩) hav
  let σ := τ * swap a u
  have hs : σ a = u := by
    unfold σ
    rw [Perm.mul_apply,swap_apply_left]
    exact (mem_cyclesOn.mp hτ).2 _ (notMem_erase _ _)
  refine ⟨σ,extend_mem_cyclesOn hτ (mem_erase.mpr ⟨hau,ha⟩) hu,?_,by simp,?_⟩
  · unfold σ
    rw [Perm.mul_apply,swap_apply_right,he]
  intro i hi
  have hh : σ i = u := (mem_singleton.mp hi)
  rw [hh,σ.injective (hh.trans hs.symm)]
  exact hc

def splice (σ : Perm (Fin m)) (a i j : Fin m) := σ * swap a j * swap a i

theorem splice_cycle (hσ : σ ∈ cyclesOn ((S.erase i).erase j)) (hi : i ∈ S)
    (hj : j ∈ S) (hji : j ≠ i) (ha : a ∈ (S.erase i).erase j) :
    splice σ a i j ∈ cyclesOn S :=
  extend_mem_cyclesOn (extend_mem_cyclesOn hσ ha (mem_erase.mpr ⟨hji,hj⟩))
    (mem_erase.mp ha).2 hi

theorem splice_first (hσ : σ ∈ cyclesOn ((S.erase i).erase j)) (ha : a ≠ i) (hj : j ≠ i) :
    splice σ a i j a = i := by
  rw [splice,Perm.mul_apply,swap_apply_left,Perm.mul_apply,swap_apply_of_ne_of_ne ha.symm hj.symm]
  exact (mem_cyclesOn.mp hσ).2 _ (by simp)

theorem splice_middle (hσ : σ ∈ cyclesOn ((S.erase i).erase j)) (a : Fin m) :
    splice σ a i j i = j := by
  rw [splice,Perm.mul_apply,swap_apply_right,Perm.mul_apply,swap_apply_left]
  exact (mem_cyclesOn.mp hσ).2 _ (notMem_erase _ _)

theorem splice_last (σ : Perm (Fin m)) (ha : a ≠ j) (hji : j ≠ i) :
    splice σ a i j j = σ a := by
  rw [splice,Perm.mul_apply,swap_apply_of_ne_of_ne ha.symm hji,Perm.mul_apply,swap_apply_right]

theorem splice_other (σ : Perm (Fin m)) {x : Fin m} (ha : x ≠ a) (hi : x ≠ i) (hj : x ≠ j) :
    splice σ a i j x = σ x := by
  rw [splice,Perm.mul_apply,swap_apply_of_ne_of_ne ha hi,Perm.mul_apply,
    swap_apply_of_ne_of_ne ha hj]

theorem Routing.insert_pair (p : Routing C H ((S.erase i).erase (t i)) u v t σ)
    (hi : i ∈ S) (hn : i ∉ H) (hj : t i ∈ S) (hf : t i ∉ H) (hji : t i ≠ i)
    (ha : a ∈ (S.erase i).erase (t i)) (haH : a ∉ H)
    (hau : a ≠ u) (hiu : i ≠ u) (hju : t i ≠ u)
    (hc : C a = C i) (he : C (t i) = C i) :
    Routing C (insert i H) S u v t (splice σ a i (t i)) := by
  let τ := splice σ a i (t i)
  have h₁ := (mem_erase.mp (mem_erase.mp ha).2).1
  have h₂ := (mem_erase.mp ha).1
  have hτ : τ a = i := splice_first p.cycle h₁ hji
  have hμ : τ i = t i := splice_middle p.cycle a
  have ht : τ (t i) = σ a := splice_last σ h₂ hji
  constructor
  · exact splice_cycle p.cycle hi hj hji ha
  · exact (splice_other σ hau.symm hiu.symm hju.symm).trans p.pivot
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hμ
    exact (splice_other (a := a) (x := x) (i := i) (j := t i) σ (fun h => haH (h ▸ hx)) (fun h => hn (h ▸ hx))
      (fun h => hf (h ▸ hx))).trans (p.assigned x hx)
  intro x hx
  change τ x ∈ _ at hx
  change _ = C (τ x)
  by_cases hxi : τ x = i
  · rw [hxi,τ.injective (hxi.trans hτ.symm)]
    exact hc
  have hh : τ x ∈ insert u H := by
    rcases mem_insert.mp hx with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left hxi)
  by_cases hxt : x = t i
  · subst x
    rw [ht] at hh ⊢
    exact he.trans (hc.symm.trans (p.enters _ hh))
  by_cases hxi' : x = i
  · subst x; rw [hμ]; exact he.symm
  have hxa : x ≠ a := fun h => hxi (h ▸ hτ)
  have hη : τ x = σ x := splice_other σ hxa hxi' hxt
  rw [hη] at hh ⊢
  exact p.enters _ hh

end QGCT.Gap.Slices.Cut.Tour
