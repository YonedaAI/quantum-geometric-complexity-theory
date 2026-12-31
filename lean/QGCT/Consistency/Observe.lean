module

public import QGCT.Consistency.Improvement

/-!
# Shared outputs followed by a free decoder

A single set of observable Boolean wires determines the answer.
The decoder need not be charged, and may even vary with the
restriction under consideration. The gates generating the wires
are shared as in the usual CSLib model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


def Sees (O : Finset (Bit n)) (f : Bit n) :=
  ∀ x y, (∀ v ∈ O, v x = v y) → f x = f y

def Produces (D : Finset (Node n)) (O : Finset (Bit n)) :=
  ∀ v ∈ O, v ∈ Span (basis n) D

structure Core (D : Finset (Node n)) (O : Finset (Bit n)) : Prop where
  live : Produces D O
  minimal : ∀ T ⊆ D, Produces T O → D ⊆ T

theorem Produces.core (hf : Produces D O) :
    ∃ T ⊆ D, Core T O := by
  let candidates := D.powerset.filter fun T => Produces T O
  have hd : D ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image candidates Finset.card ⟨_,hd⟩
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  have h := mem_powerset.mp ht
  refine ⟨T,h,hf,fun R hr hf' => ?_⟩
  have he := hm R (mem_filter.mpr ⟨mem_powerset.mpr (hr.trans h),hf'⟩)
  exact (eq_of_subset_of_card_le hr he).ge

theorem Sees.changes (h : Sees O f) (he : f x ≠ f y) : ∃ v ∈ O, v x ≠ v y := by
  by_contra! hn
  exact he (h x y hn)

namespace Core

variable (e : Core D O)
include e

theorem unseen (hg : g ∈ D) : g.out ∉ Span (basis n) (D.erase g) := by
  intro hu
  apply notMem_erase g D
  refine e.minimal _ (erase_subset _ _) ?_ hg
  intro v hv
  apply e.live v hv
  refine ⟨fun _ => start,?_⟩
  intro b hb ht
  by_cases hbg : b = g
  · rwa [hbg]
  exact step (mem_erase.mpr ⟨hbg,hb⟩) ht

theorem witness (hg : g ∈ D) : ∃ v ∈ O, ∃ T ⊆ D, g ∈ T ∧ Essential (basis n) T v := by
  by_contra! hn
  apply notMem_erase g D
  refine e.minimal _ (erase_subset _ _) ?_ hg
  intro v hv
  obtain ⟨T,ht,h⟩ := minimize (e.live v hv)
  exact span_mono (show T ⊆ D.erase g from fun b hb => mem_erase.mpr
    ⟨fun he => hn v hv T ht (he ▸ hb) h,ht hb⟩) h.generates

theorem fresh (hg : g ∈ D) : ¬ Source (basis n) g.out := fun h => e.unseen hg (start h)

theorem new (hg : g ∈ D) : g.out ∉ g.args := by
  obtain ⟨_,_,_,_,hg,h⟩ := e.witness hg
  exact h.new hg

theorem used (hg : g ∈ D) (he : g.out ∉ O) : ∃ b ∈ D, g.out ∈ b.args := by
  obtain ⟨v,hv,_,ht,hg,h⟩ := e.witness hg
  obtain ⟨b,hb,hu⟩ := h.used hg (fun hn => he (hn ▸ hv))
  exact ⟨b,ht hb,hu⟩

theorem first (ht : T.Nonempty) (hs : T ⊆ D) :
    ∃ b ∈ T, ∀ u ∈ b.args, u ∈ Span (basis n) (D \ T) := by
  by_contra! hn
  have hf : Produces (D \ T) O := by
    intro v hv
    apply e.live v hv
    refine ⟨fun _ => start,?_⟩
    intro b hb hu
    by_cases he : b ∈ T
    · obtain ⟨u,h₁,h₂⟩ := hn b he
      exact (h₂ (hu u h₁)).elim
    exact step (mem_sdiff.mpr ⟨hb,he⟩) hu
  obtain ⟨b,hb⟩ := ht
  exact (mem_sdiff.mp (e.minimal _ sdiff_subset hf (hs hb))).2 hb

theorem args (hg : g ∈ D) (hu : u ∈ g.args) : u ∈ Span (basis n) (D.erase g) := by
  obtain ⟨b,hb,hh⟩ := e.first (singleton_nonempty g) (singleton_subset_iff.mpr hg)
  rw [mem_singleton] at hb
  subst b
  rw [sdiff_singleton_eq_erase] at hh
  exact hh _ hu

theorem distinct (hg : g ∈ D) (hh : h ∈ D) (hne : g ≠ h) : g.out ≠ h.out := by
  intro he
  obtain ⟨b,hb,ht⟩ := e.first (show ({g,h} : Finset (Node n)).Nonempty by simp)
    (insert_subset_iff.mpr ⟨hg,singleton_subset_iff.mpr hh⟩)
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl | rfl
  · apply e.unseen hh
    rw [←he]
    apply step (mem_erase.mpr ⟨hne,hg⟩)
    exact fun _ h => span_mono (by intro u hu; simp at hu ⊢; tauto) (ht _ h)
  apply e.unseen hg
  rw [he]
  apply step (mem_erase.mpr ⟨hne.symm,hh⟩)
  exact fun _ h => span_mono (by intro u hu; simp at hu ⊢; tauto) (ht _ h)

theorem inj : Set.InjOn (Node.out (n := n)) ↑D :=
  fun _ hg _ hh h => of_not_not fun hn => e.distinct hg hh hn h

theorem predecessor (ht : T ⊆ D) (hh : h ∈ T) (hw : Essential (basis n) T v)
    (hg : g ∈ D) (hu : g.out ∈ h.args) : g ∈ T := by
  by_contra hn
  obtain ⟨b,hb,h⟩ := hw.first (singleton_nonempty h) (singleton_subset_iff.mpr hh)
  rw [mem_singleton] at hb
  subst b
  refine e.unseen hg (span_mono ?_ (h _ hu))
  intro c hc
  have hc := (mem_sdiff.mp hc).1
  exact mem_erase.mpr ⟨fun he => hn (he ▸ hc),ht hc⟩

theorem no_adjacent (hp : u ∈ basis n) (hg : g ∈ D) (hh : h ∈ D)
    (hu : u ∈ g.args) (hv : u ∈ h.args) : g.out ∉ h.args := by
  obtain ⟨_,_,_,ht,hh,hw⟩ := e.witness hh
  intro ha
  exact hw.no_adjacent hp (e.predecessor ht hh hw hg ha) hh hu hv ha

theorem wire_count (A : Finset (Fin n)) :
    (wires A D).card = A.card + D.card := by
  have hd : Disjoint (A.image primary) (D.image Node.out) := by
    apply disjoint_left.mpr
    intro v hv he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    exact e.fresh hg (Or.inl (image_mono primary (subset_univ _) hv))
  rw [wires,card_union_of_disjoint hd,card_image_of_injective _ (primary_injective n),
    card_image_of_injOn e.inj]

end Core

end QGCT.Consistency.Pruning.Observer
