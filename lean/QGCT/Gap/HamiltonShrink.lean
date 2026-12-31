module

public import QGCT.Gap.HamiltonWitness

/-!
# Contracting one forced successor in the presence of fixed arcs

A chosen vertex v receives only the arc from u. Thus u must use
that arc even if some of its other outgoing arcs are fixed to true.
After removing v from the active set, its old outgoing entries
become the outgoing entries of u.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

def inflate (u v : Fin m) (x : BitString (m*m)) :=
  indexed fun i j =>
    if j = v then decide (i = u)
    else if i = u ∨ (i = v ∧ j = u) then false
    else x (arc (if i = v then u else i) j)

@[simp] theorem inflate_arc :
    inflate u v x (arc i j) =
      if j = v then decide (i = u)
      else if i = u ∨ (i = v ∧ j = u) then false
      else x (arc (if i = v then u else i) j) := indexed_arc _ _ _

theorem inflate_simple (u v : Fin m) : Simple (inflate u v) := by
  intro e h
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
  change Live (inflate u v) (fun x => x (arc i j)) at h
  by_cases hj : j = v
  · exact (h ⟨decide (i=u),funext fun x => by simp [hj]⟩).elim
  by_cases hi : i = u ∨ (i = v ∧ j = u)
  · exact (h ⟨false,funext fun x => by simp [hj,hi]⟩).elim
  exact ⟨arc (if i = v then u else i) j,fun x => by
    change inflate u v x (arc i j) = _
    simp [hj,hi]⟩

theorem no_loop (hc : 2 ≤ U.card) (hσ : σ ∈ cyclesOn U) (hi : i ∈ U) : σ i ≠ i :=
  (mem_cyclesOn.mp hσ).1.apply_ne
    (nontrivial_coe.mpr (one_lt_card_iff_nontrivial.mp hc)) hi

theorem bypass (h : 2 ≤ (U.erase v).card) (hσ : σ ∈ cyclesOn (U.erase v))
    (hi : i ∈ U.erase v) (huv : u ≠ v) (A : Finset (Fin m)) (z : BitString m)
    (x : BitString (m*m)) :
    assign u A z (inflate u v x) (arc (swap u v i) (σ i)) = x (arc i (σ i)) := by
  have hin := (mem_erase.mp hi).1
  have hs := (mem_erase.mp (cycle_inside hσ hi)).1
  by_cases he : i = u
  · subst i
    simp [hs,huv.symm,no_loop h hσ hi]
  rw [swap_apply_of_ne_of_ne he hin]
  simp [he,hin,hs]

theorem forced (hv : v ∈ U) (hσ : σ ∈ cyclesOn U)
    (he : ∀ i ∈ U, assign u A z (inflate u v x) (arc i (σ i)) = true) :
    σ u = v := by
  have ht := he (σ.symm v) (predecessor_inside hσ hv)
  by_cases hs : σ.symm v = u
  · rw [← hs,Equiv.apply_symm_apply]
  simp [hs] at ht

theorem contraction (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (h : 2 ≤ (U.erase v).card) (ha : v ∉ A) (z : BitString m) :
    row U u A z ∘ inflate u v = graph (U.erase v) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  change graph U (assign u A z (inflate u v x)) = true ↔ _
  rw [graph_iff,graph_iff]
  constructor
  · rintro ⟨σ,hσ,he⟩
    have hs := forced hv hσ he
    have ht := contract_mem_cyclesOn hσ hu hs
    refine ⟨_,ht,fun i hi => ?_⟩
    rw [← bypass h ht hi huv A z x]
    have hh : swap u v i ∈ U := by
      by_cases hiu : i = u
      · rw [hiu,swap_apply_left]; exact hv
      rw [swap_apply_of_ne_of_ne hiu (mem_erase.mp hi).1]
      exact (mem_erase.mp hi).2
    exact he _ hh
  rintro ⟨τ,hτ,he⟩
  have hi : u ∈ U.erase v := mem_erase.mpr ⟨huv,hu⟩
  refine ⟨_,extend_mem_cyclesOn hτ hi hv,fun i hi' => ?_⟩
  rw [Perm.mul_apply]
  by_cases hiu : i = u
  · subst i
    have ht := (mem_cyclesOn.mp hτ).2 v (notMem_erase _ _)
    simp [ht,ha]
  have hj : swap u v i ∈ U.erase v := by
    by_cases hiv : i = v
    · rw [hiv,swap_apply_right]; exact hi
    rw [swap_apply_of_ne_of_ne hiu hiv]
    exact mem_erase.mpr ⟨hiv,hi'⟩
  have hb := bypass h hτ hj huv A z x
  rw [swap_apply_self] at hb
  exact hb.trans (he _ hj)

end QGCT.Gap.Slices.Cut.Hamilton
