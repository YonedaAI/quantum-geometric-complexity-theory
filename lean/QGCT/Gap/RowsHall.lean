module

public import QGCT.Gap.RowsCycle

/-!
# Essentiality under a cap on positive row entries

The Hall obstruction only needs the images of the old rows to
avoid positive locations in the current row. These images need
not be fresh vertices.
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

def Safe (C : Fin m → Fin k) (H : Finset (Fin m)) (z : Fin k → Fin m) :=
  ∀ g, C (z g) = g ∧ z g ∉ H

def Clean (C : Fin m → Fin k) (H : Finset (Fin m)) (z : Fin k → Fin m) (M : Mask m) :=
  ∀ i j, M (arc i j) ≠ none → i ∈ H ∧ C i ≠ C j ∧ j ≠ z (C j)

theorem Clean.mono (h : Clean C H z M) (hs : H ⊆ S) : Clean C S z M :=
  fun i j he => ⟨hs (h i j he).1,(h i j he).2⟩

theorem Clean.free (h : Clean C H z M) (hi : i ∉ H) (j : Fin m) : M (arc i j) = none :=
  by_contra fun he => hi (h i j he).1

theorem Clean.anchor (h : Clean C H z M) (hs : Safe C S z) (i : Fin m) (g : Fin k) :
    M (arc i (z g)) = none :=
  by_contra fun he => (h i _ he).2.2 (by rw [(hs g).1])

theorem Order.present (h : Order C H univ A u v σ)
    (hc : Clean C (insert u H) z M) (he : M (arc u v) = none) :
    test M (witness σ) = true := by
  refine (test_iff false).mpr ⟨σ,h.cycle,fun i => ?_⟩
  have hh : M (arc i (σ i)) = none := by
    by_cases hi : i = u
    · rwa [hi,h.pivot]
    by_contra ht
    obtain ⟨hi',hne,_⟩ := hc _ _ ht
    exact hne (h.internal i ((mem_insert.mp hi').resolve_left hi)).symm
  change Tour.fill M _ (arc i (σ i)) = true
  rw [fill_none hh,witness_arc,decide_eq_true rfl]

theorem Order.predecessor (h : Order C H univ A u v σ)
    (hc : Clean C (insert u H) z M) (he : M (arc u v) = none)
    (hz : ∀ a ∈ A, M (arc u a) ≠ some true) (hi : i ∈ insert u H)
    (hj : Tour.fill M (Function.update (witness σ) (arc u v) false) (arc j (σ i)) = true) :
    j ∈ H := by
  by_contra hn
  have hm : M (arc j (σ i)) ≠ some true := by
    by_cases hju : j = u
    · subst j
      rcases mem_insert.mp hi with h'|hi
      · rw [h',h.pivot,he]; simp
      exact hz _ (h.hits _ hi)
    rw [hc.free (by simp [hju,hn])]
    simp
  have hh := fill_true hj hm
  by_cases eq : arc j (σ i) = arc u v
  · rw [eq,Function.update_self] at hh; contradiction
  rw [Function.update_of_ne eq,witness_arc,decide_eq_true_eq] at hh
  have hji : j = i := σ.injective hh
  have hiu : i = u := (mem_insert.mp hi).resolve_right (hji ▸ hn)
  exact eq (arc_eq.mpr ⟨hji.trans hiu,by rw [hiu,h.pivot]⟩)

theorem Order.essential (h : Order C H univ A u v σ)
    (hc : Clean C (insert u H) z M) (he : M (arc u v) = none)
    (hz : ∀ a ∈ A, M (arc u a) ≠ some true) (hu : u ∉ H) :
    Uses (test M) (arc u v) := by
  refine ⟨witness σ,?_⟩
  rw [h.present hc he,witness_arc,decide_eq_true h.pivot,Bool.not_true]
  intro hah
  obtain ⟨τ,_,ht⟩ := (test_iff false).mp hah
  have hh : Set.MapsTo (τ.symm ∘ σ) (insert u H : Finset _) H := by
    intro i hi
    apply h.predecessor hc he hz hi
    simpa [slot] using ht (τ.symm (σ i))
  have hh' := card_le_card_of_injOn _ hh (τ.symm.injective.comp σ.injective).injOn
  rw [card_insert_of_notMem hu] at hh'
  omega

end QGCT.Gap.Slices.Cut.Rows
