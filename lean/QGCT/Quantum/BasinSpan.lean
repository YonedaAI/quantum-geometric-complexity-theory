module

public import QGCT.Quantum.BasinClusters

/-!
# A connected component needs all but one internal link

Grow a nonempty set while retaining at least its cardinality minus
one links. Adding an adjacent node contributes at least one new link
in either direction. A maximal such set is closed.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin


open scoped Classical

variable {n : ℕ} {C : Circuit signature n 1} {I H B : Finset (Fin C.size)}
    {g h y z : Fin C.size}

def links (C : Circuit signature n 1) (H B : Finset (Fin C.size)) :=
  ∑ g ∈ B, (slots C H g).card

lemma links_mono (h : B ⊆ H) : links C B I ≤ links C H I :=
  sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ h)

private lemma advance (ng : g ∉ B) (hh : h ∈ B) (e : Joined C g h) :
    links C B B + 1 ≤ links C (insert g B) (insert g B) := by
  have h₀ : links C B B ≤ links C (insert g B) B := links_mono (subset_insert _ _)
  unfold links at *
  rw [sum_insert ng]
  rcases e with e | e
  · have h₁ : ∑ u ∈ B, ((slots C B u).card+if u = h then 1 else 0) ≤
        ∑ u ∈ B, (slots C (insert g B) u).card := by
      apply sum_le_sum
      intro u hu
      by_cases he : u = h
      · subst u
        rw [ite_eq_left rfl,slots,slots,filter_insert,ite_eq_left e,
          card_insert_of_notMem (fun hn => ng (mem_filter.mp hn).1)]
      rw [ite_eq_right he,add_zero]
      exact card_le_card (filter_subset_filter _ (subset_insert _ _))
    rw [sum_add_distrib,sum_boole,filter_eq',ite_eq_left hh,card_singleton] at h₁
    exact h₁.trans (Nat.le_add_left _ _)
  have hp : 0 < (slots C (insert g B) g).card :=
    card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_insert_of_mem hh,e⟩⟩
  omega

theorem connected (hy : y ∈ I) : (piece C I y).card ≤ links C (piece C I y) (piece C I y)+1 := by
  let U := piece C I y
  let F := U.powerset.filter fun H => H.Nonempty ∧ H.card ≤ links C H H+1
  have he : {y} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (self hy)),
    singleton_nonempty _,by simp⟩
  obtain ⟨B,hb,max⟩ := exists_max_image F Finset.card ⟨_,he⟩
  obtain ⟨hs,hn,hc⟩ := mem_filter.mp hb
  have hB := mem_powerset.mp hs
  have step (g h) (hg : g ∈ I) (hh : h ∈ B) (e : Joined C h g) : g ∈ B := by
    by_contra ng
    have ht := joined (hB hh) hg e
    have h := advance ng hh (show Joined C g h from Or.symm e)
    have hw : (insert g B).card = B.card+1 := card_insert_of_notMem ng
    have hr : insert g B ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ht hB),insert_nonempty _ _,by omega⟩
    exact (by omega : B.card < (insert g B).card).not_ge (max _ hr)
  have hcl : Closed C I B := fun g hg h hh e =>
    ⟨fun hu => step _ _ hh hu e,fun hu => step _ _ hg hu (Or.symm e)⟩
  rw [Subset.antisymm (minimal hB hn hcl) hB]
  exact hc

end QGCT.Quantum.Basin
