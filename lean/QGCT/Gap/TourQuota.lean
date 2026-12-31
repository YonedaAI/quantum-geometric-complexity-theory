module

public import QGCT.Gap.TourHall

/-!
# Supply of unused successors under a local quota

Each direction of the current pivot may see up to the quota
of positive answers in each block. The earlier assignments
may have arbitrary values.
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

variable {M : Mask m} {d : Bool} {x : BitString (m*m)} {e : Fin (m*m)}

def fresh (C : Fin m → Fin k) (H : Finset (Fin m)) (g : Fin k) :=
  part C (univ \ H) g

@[simp] theorem mem_fresh : i ∈ fresh C H g ↔ i ∉ H ∧ C i = g := by
  simp [fresh]

theorem fresh_card (C : Fin m → Fin k) (H : Finset (Fin m)) (g : Fin k) :
    (fresh C H g).card + (part C H g).card = (part C univ g).card := by
  have h : Disjoint (fresh C H g) (part C H g) := by
    exact disjoint_left.mpr fun _ h₁ h₂ => (mem_fresh.mp h₁).1 (mem_part.mp h₂).1
  rw [← card_union_of_disjoint h]
  congr 1
  ext x
  by_cases hx : x ∈ H <;> simp [hx]

def Space (C : Fin m → Fin k) (H : Finset (Fin m)) : Prop :=
  ∀ g, (part C H g).card + 3 ≤ (fresh C H g).card

def quota (C : Fin m → Fin k) (H : Finset (Fin m)) (g : Fin k) :=
  (fresh C H g).card - ((part C H g).card + 3)

def Good (C : Fin m → Fin k) (H : Finset (Fin m)) (u : Fin m) (M : Mask m) : Prop :=
  ∀ (d : Bool) (g : Fin k),
    ((fresh C H g).filter fun i => M (slot d u i) = some true).card ≤ quota C H g

theorem Clear.good (h : Clear C H M) (hu : u ∉ H) : Good C H u M := by
  intro d g
  have he : ((fresh C H g).filter fun i => M (Tour.slot d u i) = some true) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    rw [h.free hu (mem_fresh.mp h₁).1] at h₂
    contradiction
  rw [he,card_empty]
  omega

theorem Good.available (h : Good C H u M) (hs : Space C H) (d : Bool) (v : Fin m) :
    ∃ t, Supply C H u v t ∧ ∀ i ∈ H, M (slot d u (t i)) ≠ some true := by
  let P := fun i => M (slot d u i) = some true
  let A := ((univ \ H).filter fun i => ¬P i)
  have hh (g) : (part C H g).card+3 ≤ (part C A g).card := by
    have he : part C A g = ((fresh C H g).filter fun i => ¬P i) := by
      ext i
      simp [A,and_assoc,and_comm]
    rw [he]
    have hn := card_filter_add_card_filter_not (s := fresh C H g) P
    have hq : ((fresh C H g).filter P).card ≤
        (fresh C H g).card - ((part C H g).card + 3) := h d g
    specialize hs g
    omega
  have ha : ∀ i ∈ (A.erase u).erase v, i ∉ H ∧ i ≠ u ∧ i ≠ v := by
    intro i hi
    simp [A] at hi
    exact ⟨hi.2.2.1,hi.2.1,hi.1⟩
  have hb (g) : (part C H g).card < (part C ((A.erase u).erase v) g).card := by
    have he : part C ((A.erase u).erase v) g = ((part C A g).erase u).erase v := by
      ext i; simp [and_assoc]
    rw [he,card_erase_eq_ite,card_erase_eq_ite]
    specialize hh g
    split_ifs <;> omega
  obtain ⟨t,ht,he⟩ := supply C H _ u v ha hb
  refine ⟨t,ht,fun i hi => ?_⟩
  exact (mem_filter.mp (mem_erase.mp (mem_erase.mp (he i hi)).2).2).2

theorem Good.essential (h : Good C H u M) (hs : Space C H)
    (hc : Clear C (insert u H) M) (hu : u ∉ H) (hv : v ∉ H) (hne : u ≠ v)
    (he : M (slot d u v) = none) : Uses (test M) (slot d u v) := by
  obtain ⟨t,p,hz⟩ := h.available hs d v
  obtain ⟨σ,hσ⟩ := p.tour hu hv hne
  exact hσ.essential p hc he hz hu hv hne

end QGCT.Gap.Slices.Cut.Tour
