module

public import QGCT.Gap.TourQuota

/-!
# Assigning edges in one block and one direction

Index an assignment by the set of exposed positions and its
subset of positive entries. Different directional blocks for
the pivot are disjoint.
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
variable {B : Finset (Fin m)} {s z : Bool × Fin k} {J : Finset (Bool × Fin k)}

def patch (M : Mask m) (d : Bool) (u : Fin m) (A B : Finset (Fin m)) : Mask m :=
  fun e => if e ∈ A.image (slot d u) then some (decide (e ∈ B.image (slot d u))) else M e

@[simp] theorem patch_slot :
    patch M d u A B (slot d u i) =
      if i ∈ A then some (decide (i ∈ B)) else M (slot d u i) := by
  simp [patch,slot_eq]

@[simp] theorem patch_empty (M : Mask m) (d : Bool) (u : Fin m) :
    patch M d u ∅ ∅ = M := by funext e; simp [patch]

theorem patch_next (hi : i ∉ A) (hb : B ⊆ A) (he : M (slot d u i) = none) (b : Bool) :
    test (patch M d u A B) ∘ pin (slot d u i) b =
      test (patch M d u (insert i A) (if b then insert i B else B)) := by
  funext x
  apply congrArg (directedHamiltonian _)
  funext e
  by_cases hh : e = slot d u i
  · subst e
    have hn : i ∉ B := fun h => hi (hb h)
    cases b <;> simp [fill,hi,hn,he,pin]
  cases b <;> simp [fill,pin,patch,hh]

theorem patch_clear (hc : Clear C (insert u H) M) (hg : g ≠ C u)
    (ha : A ⊆ fresh C H g) (d : Bool) (B : Finset (Fin m)) :
    Clear C (insert u H) (patch M d u A B) := by
  intro i j he
  by_cases hh : arc i j ∈ A.image (slot d u)
  · obtain ⟨v,hv,heq⟩ := mem_image.mp hh
    have hn : C v ≠ C u := (mem_fresh.mp (ha hv)).2.trans_ne hg
    cases d
    · obtain ⟨rfl,rfl⟩ := arc_eq.mp heq
      exact ⟨hn.symm,.inl (mem_insert_self _ _)⟩
    obtain ⟨rfl,rfl⟩ := arc_eq.mp heq
    exact ⟨hn,.inr (mem_insert_self _ _)⟩
  simp only [patch,ite_eq_right hh] at he
  exact hc _ _ he

theorem separate (hs : s.2 ≠ C u) (hi : i ∈ fresh C H s.2) (hj : j ∈ fresh C H z.2)
    (h : slot s.1 u i = slot z.1 u j) : s = z := by
  have hc : C i ≠ C u := (mem_fresh.mp hi).2.trans_ne hs
  have hn : i ≠ u := fun h => hc (congrArg C h)
  obtain ⟨d,g⟩ := s
  obtain ⟨a,b⟩ := z
  have hg : C i = g := (mem_fresh.mp hi).2
  have hb : C j = b := (mem_fresh.mp hj).2
  cases d <;> cases a <;> simp [slot,hn] at h ⊢ <;>
    exact hg.symm.trans ((congrArg C h).trans hb)

theorem patch_other (hs : s.2 ≠ C u) (ha : A ⊆ fresh C H s.2)
    (hz : s ≠ z) (hj : j ∈ fresh C H z.2) :
    patch M s.1 u A B (slot z.1 u j) = M (slot z.1 u j) := by
  unfold patch
  refine ite_eq_right (fun hh => ?_)
  obtain ⟨i,hi,he⟩ := mem_image.mp hh
  exact hz (separate hs (ha hi) hj he)

def Free (C : Fin m → Fin k) (H : Finset (Fin m)) (u : Fin m) (M : Mask m)
    (s : Bool × Fin k) := ∀ i ∈ fresh C H s.2, M (slot s.1 u i) = none

theorem patch_good (h : Good C H u M) (hs : s.2 ≠ C u) (hf : Free C H u M s)
    (ha : A ⊆ fresh C H s.2) (hb : B.card ≤ quota C H s.2) :
    Good C H u (patch M s.1 u A B) := by
  intro d g
  by_cases he : s = (d,g)
  · subst s
    apply le_trans _ hb
    apply card_le_card
    intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    have hf' : M (slot d u i) = none := hf i hi
    by_cases hh : i ∈ A <;> simp [hh,hf'] at hm
    exact hm
  apply le_trans _ (h d g)
  apply card_le_card
  intro i hi
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,(patch_other hs ha he hi).symm.trans hm⟩

end QGCT.Gap.Slices.Cut.Tour
