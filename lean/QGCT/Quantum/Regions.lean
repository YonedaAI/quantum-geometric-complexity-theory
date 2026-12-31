module

public import QGCT.Quantum.SignalBudget

/-!
# Disjoint input regions with a single exit

For each selected input, its region consists of internal gates and an
exit gate. A use of the input or an internal wire stays in this region.
Internal wires can branch and meet again. Gates may also receive
arbitrary inputs from outside, provided they read at least one wire
from their own region. Only the exits can coincide across regions.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

def Inside {n : ℕ} {C : Circuit signature n 1} (i : Fin n) (B : Finset (Fin C.size))
    (w : Wire n C.size) : Prop := w = .input i ∨ ∃ g ∈ B, w = .gate g

structure Regions (C : Circuit signature n 1) (U : Finset (Fin n)) where
  body : ↥U → Finset (Fin C.size)
  tip : ↥U → Fin C.size
  separate : ∀ i j, i ≠ j → Disjoint (body i) (body j)
  outside : ∀ i j, tip i ∉ body j
  before : ∀ i g, g ∈ body i → g < tip i
  attached : ∀ i g, g ∈ insert (tip i) (body i) →
    ∃ w ∈ args C g, Inside (C := C) i.val (body i) w
  closed : ∀ i (p : C.Slot), Inside (C := C) i.val (body i) (C.slotWire p) →
    p.1 ∈ insert (tip i) (body i)

namespace Regions

variable {n t : ℕ} {C : Circuit signature n 1} {U : Finset (Fin n)} (R : Regions C U)

def cover (i : ↥U) := insert (R.tip i) (R.body i)

def after (i : ↥U) := univ.filter fun j => R.tip i < R.tip j

def early (t : ℕ) := univ.filter fun i => t < (R.after i).card

def starts (P : Finset ↥U) : Set (Wire n C.size) :=
  {w | ∃ i ∈ P, Inside (C := C) i.val (R.body i) w}

lemma cover_card (i : ↥U) : (R.cover i).card = (R.body i).card + 1 :=
  card_insert_of_notMem (R.outside i i)

lemma owner {i j : ↥U} {w : Wire n C.size} (hi : Inside (C := C) i.val (R.body i) w)
    (hj : Inside (C := C) j.val (R.body j) w) : i = j := by
  rcases hi with hi | ⟨g,hg,hi⟩ <;> rcases hj with hj | ⟨q,hq,hj⟩
  · exact Subtype.ext (Wire.input.inj (hi.symm.trans hj))
  · cases hi.symm.trans hj
  · cases hi.symm.trans hj
  · by_contra h
    exact disjoint_left.mp (R.separate i j h) hg (Wire.gate.inj (hj.symm.trans hi) ▸ hq)

lemma early_card (t : ℕ) : U.card ≤ (R.early t).card + (t+2) := by
  have hcomp : (R.early t)ᶜ.card ≤ t+2 := by
    by_cases hn : (R.early t)ᶜ.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp
    obtain ⟨i,hi,hmin⟩ := exists_min_image _ R.tip hn
    have hsmall : (R.after i).card ≤ t :=
      le_of_not_gt fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    let eqs := univ.filter fun j => R.tip j = R.tip i
    have heqs : eqs.card ≤ 2 := by
      choose pin hp hv using fun j => R.attached j _ (mem_insert_self _ _)
      have hle : eqs.card ≤ (args C (R.tip i)).card := by
        apply card_le_card_of_injOn pin
        · intro j hj
          exact (mem_filter.mp (show j ∈ eqs from hj)).2 ▸ hp j
        · exact fun a _ b _ h => R.owner (hv a) (h.symm ▸ hv b)
      exact hle.trans (card_args _ _)
    have hsub : (R.early t)ᶜ ⊆ R.after i ∪ eqs := by
      intro j hj
      rcases (hmin j hj).eq_or_lt with h | h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hsmall heqs))
  have hsum := card_add_card_compl (R.early t)
  rw [Fintype.card_coe] at hsum
  omega

lemma starts_exit {P : Finset ↥U} {p : C.Slot} (hp : C.slotWire p ∈ R.starts P)
    (ho : Wire.gate p.1 ∉ R.starts P) : ∃ i ∈ P, p.1 = R.tip i := by
  obtain ⟨i,hi,h⟩ := hp
  exact ⟨i,hi,(mem_insert.mp (R.closed _ p h)).resolve_right fun hg =>
    ho ⟨i,hi,Or.inr ⟨_,hg,rfl⟩⟩⟩

lemma tip_outside (P : Finset ↥U) (i : ↥U) : Wire.gate (R.tip i) ∉ R.starts P := by
  rintro ⟨j,_,h | ⟨g,hg,h⟩⟩
  · cases h
  · exact R.outside i j (Wire.gate.inj h ▸ hg)

lemma output_outside (hn : C.NoDeadGates) (P : Finset ↥U) : C.outputs 0 ∉ R.starts P := by
  rintro ⟨i,_,h | ⟨g,hg,h⟩⟩
  · have hr := output_rank hn (R.tip i)
    rw [h] at hr
    simp only [Wire.rank] at hr
    omega
  · have hr := output_rank hn (R.tip i)
    have he := R.before i g hg
    rw [h] at hr
    simp only [Wire.rank] at hr
    omega

lemma changed {P : Finset ↥U} {x y : BitString n}
    (hxy : ∀ e, (∀ i ∈ P, i.val ≠ e) → x e = y e)
    {w : Wire n C.size} (hw : w ∉ R.starts P) (h : traceAt C x w ≠ traceAt C y w) :
    ∃ i ∈ P, (Wire.gate (R.tip i) : Wire n C.size).rank ≤ w.rank ∧
      traceAt C x (.gate (R.tip i)) ≠ traceAt C y (.gate (R.tip i)) := by
  have hu (e) (he : x e ≠ y e) : Wire.input e ∈ R.starts P := by
    by_contra hi
    exact he (hxy e (fun i h h' => hi ⟨i,h,Or.inl (congrArg Wire.input h'.symm)⟩))
  obtain ⟨p,hp,ho,hr,he⟩ := escape C _ hu w hw h
  obtain ⟨i,hi,hg⟩ := R.starts_exit hp ho
  rw [hg] at hr he
  exact ⟨i,hi,hr,he⟩

end Regions
end QGCT.Quantum.Components
