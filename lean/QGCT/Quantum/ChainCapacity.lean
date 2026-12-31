module

public import QGCT.Quantum.ChainMerge

/-!
# Counting available arguments of first and second gates

Each gate accepts at most two distinct inputs. A first gate already
uses a raw input, and an early second gate already uses a first gate.
Thus at most one argument in either type can carry an early second
gate. Other gates have room for at most two.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

variable {n k t : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}

def args (C : Circuit signature n 1) (g : Fin C.size) : Finset (Wire n C.size) :=
  univ.image (C.program.lines g).wires

lemma card_args (C : Circuit signature n 1) (g : Fin C.size) : (args C g).card ≤ 2 :=
  card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact Unbranched.arity_le_two _)

lemma slot_in (p : C.Slot) : C.slotWire p ∈ args C p.1 :=
  mem_image_of_mem _ (mem_univ p.2)

lemma slot_of_mem {g : Fin C.size} {w : Wire n C.size} (hw : w ∈ args C g) :
    ∃ p : C.Slot, p.1 = g ∧ C.slotWire p = w := by
  obtain ⟨a,_,ha⟩ := mem_image.mp hw
  exact ⟨⟨g,a⟩,rfl,ha⟩

namespace Chains

variable (R : Chains C E)

def level (t : ℕ) : Finset (Fin C.size) := (R.early t).image R.second

def outside (t : ℕ) : Finset (Fin C.size) := (R.toReaders.marked ∪ R.level t)ᶜ

def fans (D : Finset (Fin C.size)) (i : ↥E) :=
  D.filter fun g => Wire.gate (R.second i) ∈ args C g

lemma second_arg (i : ↥E) : Wire.gate (R.first i) ∈ args C (R.second i) := by
  have h := slot_in (C := C) (R.later i)
  rw [R.gateSource i] at h
  exact h

lemma early_card (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) (t : ℕ) :
    E.card ≤ (R.early t).card + (t+2) := by
  have hcomp : (R.early t)ᶜ.card ≤ t+2 := by
    by_cases hn : (R.early t)ᶜ.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp
    obtain ⟨i, hi, hmin⟩ := exists_min_image _ R.second hn
    have hsmall : (R.after i).card ≤ t :=
      le_of_not_gt fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    let eqs := univ.filter fun j => R.second j = R.second i
    have heqs : eqs.card ≤ 2 := by
      have hle : eqs.card ≤ (args C (R.second i)).card := by
        apply card_le_card_of_injOn (fun j => Wire.gate (R.first j))
        · intro j hj
          exact (mem_filter.mp (show j ∈ eqs from hj)).2 ▸ R.second_arg j
        · exact (fun _ _ _ _ h => R.toReaders.marker_injective hc hf he (Wire.gate.inj h))
      exact hle.trans (card_args _ _)
    have hsub : (R.early t)ᶜ ⊆ R.after i ∪ eqs := by
      intro j hj
      rcases (hmin j hj).eq_or_lt with h | h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hsmall heqs))
  have hsum := card_add_card_compl (R.early t)
  rw [Fintype.card_coe] at hsum
  omega

lemma disjoint_levels (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (t : ℕ) : Disjoint R.toReaders.marked (R.level t) := by
  apply disjoint_left.mpr
  intro g hg hgl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  obtain ⟨j,_,hj⟩ := mem_image.mp hgl
  exact R.distinct_levels hn hc hf j i hj

lemma fan_sum (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Switch.Testable f E k t)
    (D : Finset (Fin C.size)) (r : ℕ)
    (cap : ∀ g ∈ D, 2 ≤ r ∨ (1 ≤ r ∧ ∃ w ∈ args C g, ∀ i, w ≠ .gate (R.second i))) :
    (∑ i ∈ R.early t, (R.fans D i).card) ≤ D.card * r := by
  let A := fun g => (R.early t).filter fun i => Wire.gate (R.second i) ∈ args C g
  have harg (g : Fin C.size) (hg : g ∈ D) : (A g).card ≤ r := by
    let v := fun i => (Wire.gate (R.second i) : Wire n C.size)
    have hinj : Set.InjOn v ↑(A g) := fun _ hi _ hj h =>
      R.second_injective hn hc hf ht (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Wire.gate.inj h)
    have hm (i : ↥E) (hi : i ∈ A g) : v i ∈ args C g := (mem_filter.mp hi).2
    rcases cap g hg with hr | ⟨hr,w,hw,hne⟩
    · exact (card_le_card_of_injOn v hm hinj).trans ((card_args C g).trans hr)
    have hle : (A g).card ≤ ((args C g).erase w).card :=
      card_le_card_of_injOn v (fun i hi => mem_erase.mpr ⟨(hne i).symm, hm i hi⟩) hinj
    rw [card_erase_of_mem hw] at hle
    have := card_args C g
    omega
  have he : (∑ i ∈ R.early t, (R.fans D i).card) = ∑ g ∈ D, (A g).card := by
    have hs : (∑ i ∈ R.early t, ∑ g ∈ D, if Wire.gate (R.second i) ∈ args C g then 1 else 0) =
        ∑ g ∈ D, ∑ i ∈ R.early t, if Wire.gate (R.second i) ∈ args C g then 1 else 0 := sum_comm
    simpa only [fans,A,sum_boole,Nat.cast_id] using hs
  exact he.le.trans ((sum_le_card_nsmul D _ r harg).trans_eq (smul_eq_mul _ _))

lemma first_cap (g : Fin C.size) (hg : g ∈ R.toReaders.marked) :
    2 ≤ 1 ∨ (1 ≤ 1 ∧ ∃ w ∈ args C g, ∀ i, w ≠ .gate (R.second i)) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  have h := slot_in (C := C) (R.slot i)
  rw [R.source i] at h
  exact Or.inr ⟨le_rfl,_,h,fun _ h => by contradiction⟩

lemma second_cap (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (g : Fin C.size) (hg : g ∈ R.level t) :
    2 ≤ 1 ∨ (1 ≤ 1 ∧ ∃ w ∈ args C g, ∀ i, w ≠ .gate (R.second i)) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact Or.inr ⟨le_rfl,_,R.second_arg i,
    fun j h => R.distinct_levels hn hc hf j i (Wire.gate.inj h.symm)⟩

end Chains
end QGCT.Quantum.Components
