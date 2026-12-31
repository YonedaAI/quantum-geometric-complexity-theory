module

public import QGCT.Gap.RowsHall

/-!
# A quota using the entire block

A block with h old rows reserves h+3 vertices whose entries
in the current row have not been set to true. One designated
vertex of each block remains available throughout.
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

def Room (C : Fin m → Fin k) (H : Finset (Fin m)) : Prop :=
  ∀ g, (part C H g).card + 3 ≤ (part C univ g).card

def cap (C : Fin m → Fin k) (H : Finset (Fin m)) (g : Fin k) :=
  (part C univ g).card - ((part C H g).card + 3)

def Admissible (C : Fin m → Fin k) (H : Finset (Fin m)) (u : Fin m) (M : Mask m) :=
  ∀ g, ((part C univ g).filter fun i => M (arc u i) = some true).card ≤ cap C H g

theorem Clean.admissible (h : Clean C H z M) (hu : u ∉ H) : Admissible C H u M := by
  intro g
  simp [h.free hu]

def available (M : Mask m) (u v : Fin m) :=
  (univ.filter fun i => M (arc u i) ≠ some true).erase v

theorem Admissible.room (h : Admissible C H u M) (hs : Room C H) (v : Fin m) :
    ∀ g, (part C H g).card+2 ≤ (part C (available M u v) g).card := by
  intro g
  let P := fun i => M (arc u i) = some true
  have he : part C (univ.filter fun i => ¬P i) g = (part C univ g).filter fun i => ¬P i := by
    ext i
    simp [and_comm]
  have hn := card_filter_add_card_filter_not (s := part C univ g) P
  have hq : ((part C univ g).filter P).card ≤
      (part C univ g).card - ((part C H g).card + 3) := h g
  specialize hs g
  change _ ≤ (part C ((univ.filter fun i => ¬P i).erase v) g).card
  rw [part_erase,he]
  split
  · rw [card_erase_eq_ite]; split <;> omega
  omega

theorem Safe.avoid (h : Safe C H z) (hu : u ≠ z (C u)) (g : Fin k) : z g ≠ u := by
  intro e
  apply hu
  rw [← e,(h g).1]

theorem Safe.keep (h : Safe C H z) (hu : u ≠ z (C u)) : Safe C (insert u H) z := by
  intro g
  exact ⟨(h g).1,fun e => (mem_insert.mp e).elim (h.avoid hu g) (h g).2⟩

theorem Admissible.essential (h : Admissible C H u M) (hs : Room C H)
    (hc : Clean C (insert u H) z M) (hz : Safe C H z)
    (hu : u ∉ H) (hu' : u ≠ z (C u)) (hv : v ≠ z (C v)) (hne : u ≠ v)
    (he : M (arc u v) = none) : Uses (test M) (arc u v) := by
  have ha : z (C v) ∈ available M u v := by
    apply mem_erase.mpr
    exact ⟨hv.symm,mem_filter.mpr ⟨mem_univ _,by rw [hc.anchor hz]; simp⟩⟩
  obtain ⟨σ,hσ⟩ := route hne hu (notMem_erase _ _) ha (hz.avoid hu' _)
    (hz _).2 (hz _).1 (h.room hs v)
  exact hσ.essential hc he (fun a hh => (mem_filter.mp (mem_erase.mp hh).2).2) hu

def heads (C : Fin m → Fin k) (z : Fin k → Fin m) (g : Fin k) :=
  (part C univ g).erase (z g)

@[simp] theorem mem_heads : i ∈ heads C z g ↔ i ≠ z g ∧ C i = g := by
  simp [heads]

theorem heads_card (hz : Safe C H z) (g : Fin k) :
    (heads C z g).card = (part C univ g).card - 1 := by
  rw [heads,card_erase_of_mem (by simp [(hz g).1])]

end QGCT.Gap.Slices.Cut.Rows
