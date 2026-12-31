module

public import QGCT.Quantum.RegionBound
public import QGCT.Quantum.SignalLevels

/-!
# Charge both first and second exits

For every input with a single reader, choose an exit. If this reader
itself has a unique consumer, the exit may be placed at that consumer.
Otherwise it is placed at the reader itself. Mixed choices give one
common ordering for the simultaneous index tests.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

variable {n t l : ℕ} {C : Circuit signature n 1} {U E D : Finset (Fin n)}
    {f : BooleanFunction n}

namespace Regions

def Mixed (R : Regions C U) (E D : Finset (Fin n)) : Prop :=
  (∀ i, (R.body i).card = if i.val ∈ E then 1 else 0) ∧
    ∀ i ∈ D, ∀ j, ∀ g ∈ R.cover j, Wire.input i ∉ args C g

lemma Mixed.fresh {R : Regions C U} (h : R.Mixed E D) {i : Fin n} (hi : i ∈ D) (t : ℕ) :
    Disjoint (readers C (.input i)) (R.active t) := by
  apply disjoint_left.mpr
  intro g hg hg'
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hg'
  exact h.2 i hi j g hj (mem_filter.mp hg).2

lemma Mixed.card {R : Regions C U} (h : R.Mixed E D) (he : E ⊆ U)
    (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f U (2*l+1) t) (hl : 1 ≤ l) :
    (R.active t).card ≤ U.card + E.card ∧
    U.card + E.card ≤ (R.active t).card + 2*(t+2) := by
  have hall : (∑ i, (R.cover i).card) = U.card + E.card := by
    have heq : (univ.filter fun i : ↥U => i.val ∈ E).image Subtype.val = E := by
      ext e
      constructor
      · intro hh
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
        exact (mem_filter.mp hi).2
      · intro hh
        exact mem_image.mpr ⟨⟨e,he hh⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
    have hcard := congrArg Finset.card heq
    rw [card_image_of_injective _ Subtype.val_injective] at hcard
    simp only [R.cover_card,h.1,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,
      smul_eq_mul,mul_one]
    rw [← card_filter,hcard,Nat.add_comm]
  have hrest : ∑ i ∈ (R.early t)ᶜ, (R.cover i).card ≤ 2*(t+2) := by
    have hm := sum_le_card_nsmul (R.early t)ᶜ (fun i => (R.cover i).card) 2
      (fun i _ => by rw [R.cover_card,h.1]; split <;> omega)
    rw [smul_eq_mul] at hm
    have hh := card_add_card_compl (R.early t)
    rw [Fintype.card_coe] at hh
    have := R.early_card t
    omega
  rw [← sum_add_sum_compl (R.early t)] at hall
  rw [active,card_biUnion (R.covers_disjoint hn hc ht (by omega))]
  omega

end Regions

namespace Levels

theorem mixed_regions (V : Levels C E U D t) (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f U 1) (hu : 1 < U.card) :
    ∃ R : Regions C U, R.Mixed E D := by
  let body := fun i : ↥U => if i.val ∈ E then {V.F.marker i} else (∅ : Finset _)
  let tip := fun i : ↥U => if h : i.val ∈ E then V.R.second ⟨i.val,h⟩ else V.F.marker i
  have he : Resilient f E 1 := fun i hi => hf i (V.subset hi)
  have hin := V.F.marker_injective hc hf hu
  have mark (i : ↥U) (hi : i.val ∈ E) :
      V.R.first ⟨i.val,hi⟩ = V.F.marker i :=
    V.F.sole i _ (V.R.source ⟨i.val,hi⟩)
  have mem (i : ↥U) (g) : g ∈ body i ↔ i.val ∈ E ∧ g = V.F.marker i := by
    by_cases h : i.val ∈ E <;> simp [body,h]
  have hdis (i j) (hne : i ≠ j) : Disjoint (body i) (body j) :=
    disjoint_left.mpr fun g hg hj =>
      hne (hin (((mem i g).mp hg).2.symm.trans ((mem j g).mp hj).2))
  have hout (i j) : tip i ∉ body j := by
    intro h
    obtain ⟨hj,heq⟩ := (mem j _).mp h
    unfold tip at heq
    split at heq
    · rename_i hi
      exact V.R.no_raw hn hc he ⟨i.val,hi⟩ j.val (heq.symm ▸ V.F.raw_arg j)
    · rename_i hi
      exact hi (hin heq ▸ hj)
  have hbefore (i g) (hg : g ∈ body i) : g < tip i := by
    obtain ⟨hi,rfl⟩ := (mem i _).mp hg
    rw [show tip i = V.R.second ⟨i.val,hi⟩ by simp [tip,hi],← mark i hi]
    exact V.R.progression _
  have hattach (i g) (hg : g ∈ insert (tip i) (body i)) :
      ∃ w ∈ args C g, Inside (C := C) i.val (body i) w := by
    have hraw : ∃ w ∈ args C (V.F.marker i), Inside (C := C) i.val (body i) w :=
      ⟨_,V.F.raw_arg i,Or.inl rfl⟩
    rcases mem_insert.mp hg with hg | hg
    · subst g
      unfold tip
      split
      · rename_i hi
        exact ⟨_,V.R.second_arg ⟨i.val,hi⟩,Or.inr ⟨_,(mem i _).mpr ⟨hi,mark i hi⟩,rfl⟩⟩
      · exact hraw
    · rw [((mem i _).mp hg).2]
      exact hraw
  have hclose (i : ↥U) (p : C.Slot) (ha : Inside (C := C) i.val (body i) (C.slotWire p)) :
      p.1 ∈ insert (tip i) (body i) := by
    rcases ha with h | ⟨g,hg,h⟩
    · rw [show p.1 = V.F.marker i from V.F.sole _ _ h]
      by_cases hi : i.val ∈ E
      · exact mem_insert_of_mem ((mem i _).mpr ⟨hi,rfl⟩)
      · simp [tip,hi]
    obtain ⟨hi,rfl⟩ := (mem i _).mp hg
    rw [← mark i hi] at h
    exact mem_insert.mpr (Or.inl ((V.R.gateSole _ _ h).trans
      (show V.R.second ⟨i.val,hi⟩ = tip i by simp [tip,hi])))
  let R : Regions C U := ⟨body,tip,hdis,hout,hbefore,hattach,hclose⟩
  refine ⟨R,fun i => ?_,?_⟩
  · change (body i).card = _
    unfold body
    split <;> simp
  intro i hi j g hg
  have hmark : Wire.input i ∉ args C (V.F.marker j) := fun hw =>
    disjoint_left.mp V.separate hi ((V.F.no_other_input hc hf hu j hw) ▸ j.property)
  rcases mem_insert.mp hg with hg | hg
  · change g = tip j at hg
    subst g
    unfold tip
    split
    · exact V.R.no_raw hn hc he _ _
    · exact hmark
  · rw [((mem j g).mp hg).2]
    exact hmark

end Levels
end QGCT.Quantum.Components
