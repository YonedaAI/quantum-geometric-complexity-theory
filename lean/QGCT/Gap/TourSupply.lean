module

public import QGCT.Gap.HamiltonWitness
public import QGCT.Gap.CutSegment

/-!
# A private supply of successors in each block

Assign a distinct available same-block successor to each previously
processed vertex. One more available vertex per block is reserved
as an anchor. The blocks need not have equal size.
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

def part (C : Fin m → Fin k) (H : Finset (Fin m)) (g : Fin k) :=
  H.filter fun i => C i = g

@[simp] theorem mem_part : i ∈ part C H g ↔ i ∈ H ∧ C i = g := by simp [part]

@[simp] theorem part_empty (C : Fin m → Fin k) (g : Fin k) : part C ∅ g = ∅ := by
  simp [part]

theorem part_insert (C : Fin m → Fin k) (H : Finset (Fin m)) (i : Fin m) (g : Fin k) :
    part C (insert i H) g = if C i = g then insert i (part C H g) else part C H g := by
  simp [part,filter_insert]

theorem part_mono (C : Fin m → Fin k) (g : Fin k) {H S : Finset (Fin m)} (h : H ⊆ S) :
    part C H g ⊆ part C S g := filter_subset_filter _ h

theorem part_bijection (hi : Set.InjOn t H) (he : ∀ i ∈ H, C (t i) = C i) (g : Fin k) :
    (part C (H.image t) g).card = (part C H g).card := by
  have hh : part C (H.image t) g = (part C H g).image t := by
    ext x
    constructor
    · intro hx
      obtain ⟨hy,hy'⟩ := mem_part.mp hx
      obtain ⟨y,h₁,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨y,mem_part.mpr ⟨h₁,(he _ h₁).symm.trans hy'⟩,rfl⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_part.mp hy
    exact mem_part.mpr ⟨mem_image_of_mem _ h₁,(he _ h₁).trans h₂⟩
  rw [hh,card_image_of_injOn]
  exact fun _ hx _ hy => hi (mem_part.mp hx).1 (mem_part.mp hy).1

theorem assigned (C : Fin m → Fin k) (H A : Finset (Fin m))
    (h : ∀ g, (part C H g).card ≤ (part C A g).card) :
    ∃ t : Fin m → Fin m, Set.InjOn t H ∧ ∀ i ∈ H, t i ∈ A ∧ C (t i) = C i := by
  induction H using Finset.induction_on with
  | empty => exact ⟨id,Set.injOn_id _,by simp⟩
  | @insert i H hi ih =>
    have hs (g : Fin k) := (card_le_card (part_mono C g (subset_insert i H))).trans (h g)
    obtain ⟨t,ht,he⟩ := ih hs
    have hh : (part C (H.image t) (C i)).card < (part C A (C i)).card := by
      specialize h (C i)
      rw [part_insert,ite_eq_left rfl,card_insert_of_notMem (by simp [hi])] at h
      rw [part_bijection ht (fun j hj => (he j hj).2)]
      exact h
    obtain ⟨a,ha,hna⟩ := exists_mem_notMem_of_card_lt_card hh
    obtain ⟨ha,hc⟩ := mem_part.mp ha
    have hn : a ∉ H.image t := fun hh => hna (mem_part.mpr ⟨hh,hc⟩)
    refine ⟨Function.update t i a,?_,?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with h'|hy
      · exact h'.symm
      · rw [Function.update_self,Function.update_of_ne (show y ≠ x from fun h => hi (h ▸ hy))] at hxy
        exact (hn (mem_image.mpr ⟨y,hy,hxy.symm⟩)).elim
      · subst y
        rw [Function.update_self,Function.update_of_ne (show x ≠ i from fun h => hi (h ▸ hx))] at hxy
        exact (hn (mem_image.mpr ⟨x,hx,hxy⟩)).elim
      rw [Function.update_of_ne (show x ≠ i from fun h => hi (h ▸ hx)),
        Function.update_of_ne (show y ≠ i from fun h => hi (h ▸ hy))] at hxy
      exact ht hx hy hxy
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using And.intro ha hc
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    exact he j hj

structure Supply (C : Fin m → Fin k) (H : Finset (Fin m)) (u v : Fin m)
    (t : Fin m → Fin m) : Prop where
  inj : Set.InjOn t H
  fresh : ∀ i ∈ H, t i ∉ H ∧ t i ≠ u ∧ t i ≠ v
  local_edge : ∀ i ∈ H, C (t i) = C i
  anchor : ∀ g, ∃ a, C a = g ∧ a ∉ H ∧ a ∉ H.image t ∧ a ≠ u ∧ a ≠ v

theorem supply (C : Fin m → Fin k) (H A : Finset (Fin m)) (u v : Fin m)
    (hf : ∀ i ∈ A, i ∉ H ∧ i ≠ u ∧ i ≠ v)
    (h : ∀ g, (part C H g).card < (part C A g).card) :
    ∃ t, Supply C H u v t ∧ ∀ i ∈ H, t i ∈ A := by
  obtain ⟨t,ht,he⟩ := assigned C H A (fun g => (h g).le)
  have hh (i) (hi : i ∈ H) := (he i hi).2
  refine ⟨t,⟨ht,fun i hi => hf _ (he i hi).1,hh,?_⟩,fun i hi => (he i hi).1⟩
  intro g
  have hs := h g
  rw [← part_bijection ht hh g] at hs
  obtain ⟨a,ha,hna⟩ := exists_mem_notMem_of_card_lt_card hs
  obtain ⟨ha,hc⟩ := mem_part.mp ha
  exact ⟨a,hc,(hf _ ha).1,fun hh => hna (mem_part.mpr ⟨hh,hc⟩),(hf _ ha).2⟩

end QGCT.Gap.Slices.Cut.Tour
