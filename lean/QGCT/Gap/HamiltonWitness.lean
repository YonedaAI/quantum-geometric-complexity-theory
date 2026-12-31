module

public import QGCT.Gap.HamiltonRows

/-!
# Essential arcs after exposing part of a row

A Hamiltonian witness keeps all arcs of one cycle and permits
arbitrary extra arcs with one common tail. Every other row has
only its original arc. The permutation constraint therefore
forces the original successor even at the exceptional tail.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

theorem cycle_inside (hσ : σ ∈ cyclesOn U) (hi : i ∈ U) : σ i ∈ U :=
  (mem_cyclesOn.mp hσ).1.1.mapsTo hi

theorem predecessor_inside (hσ : σ ∈ cyclesOn U) (hi : i ∈ U) : σ.symm i ∈ U :=
  (mem_cyclesOn.mp hσ).1.inv.1.mapsTo hi

theorem witness_forced {τ : Equiv.Perm (Fin m)} (hu : u ∈ U) (hσ : σ ∈ cyclesOn U)
    (hτ : τ ∈ cyclesOn U) (h : ∀ j ∈ U, j ≠ u → τ j = σ j) :
    ∀ i ∈ U, τ i = σ i := by
  intro i hi
  by_cases he : i = u
  · subst i
    let j := τ.symm (σ u)
    have hj : j ∈ U := predecessor_inside hτ (cycle_inside hσ hu)
    have ht : τ j = σ u := τ.apply_symm_apply _
    by_cases hn : j = u
    · rwa [hn] at ht
    exact (hn (σ.injective ((h _ hj hn).symm.trans ht))).elim
  exact h i hi he

theorem witness_essential (hu : u ∈ U) (hσ : σ ∈ cyclesOn U) (hw : σ u ∉ A)
    (hi : i ∈ U) (z : BitString m) : Uses (row U u A z) (arc i (σ i)) := by
  refine ⟨witness σ,?_⟩
  rw [witness_yes hσ hw,witness_arc,decide_eq_true rfl,Bool.not_true]
  intro he
  obtain ⟨τ,hτ,ht⟩ := graph_iff.mp he
  have h : ∀ j ∈ U, j ≠ u → τ j = σ j := by
    intro j hj hju
    specialize ht j hj
    rw [assign_arc,ite_eq_right (fun hh => hju hh.1)] at ht
    by_cases hen : arc j (τ j) = arc i (σ i)
    · rw [hen,Function.update_self] at ht
      contradiction
    rw [Function.update_of_ne hen,witness_arc,decide_eq_true_eq] at ht
    exact ht.symm
  specialize ht i hi
  rw [witness_forced hu hσ hτ h i hi,assign_arc] at ht
  have hn : ¬(i = u ∧ σ i ∈ A) := by rintro ⟨rfl,he'⟩; exact hw he'
  simp [hn] at ht

theorem outgoing (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (ha : v ∉ A) (z : BitString m) : Uses (row U u A z) (arc u v) := by
  obtain ⟨σ,hσ,he⟩ := arc_exists hu hv hne
  rw [← he] at ha ⊢
  exact witness_essential hu hσ ha hu z

theorem graph_surjective (hh : 2 ≤ U.card) : Function.Surjective (graph U) := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hh
  have h := outgoing hi hj hne (notMem_empty _) (fun _ => false)
  rw [row_empty] at h
  exact surjective_of_uses h

theorem incoming (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (ha : w ∉ A) (hi : i ∈ U) (hiu : i ≠ u) (hiv : i ≠ v) (z : BitString m) :
    Uses (row U u A z) (arc i v) := by
  obtain ⟨τ,hτ,he⟩ := arc_exists (mem_erase.mpr ⟨huv,hu⟩)
    (mem_erase.mpr ⟨hwv,hw⟩) huw
  let σ := τ * swap i v
  have hσ : σ ∈ cyclesOn U := extend_mem_cyclesOn hτ (mem_erase.mpr ⟨hiv,hi⟩) hv
  have hs : σ u = w := by
    unfold σ
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hiu.symm huv,he]
  have h : σ i = v := by
    unfold σ
    rw [Perm.mul_apply,swap_apply_left]
    exact (mem_cyclesOn.mp hτ).2 _ (notMem_erase _ _)
  rw [← h]
  exact witness_essential hu hσ (by rw [hs]; exact ha) hi z

theorem reverse (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (ha : w ∉ A) (z : BitString m) : Uses (row U u A z) (arc v u) := by
  obtain ⟨τ,hτ,he⟩ := arc_exists (mem_erase.mpr ⟨huv,hu⟩)
    (mem_erase.mpr ⟨hwv,hw⟩) huw
  let i := τ.symm u
  have hi : i ∈ U.erase v := predecessor_inside hτ (mem_erase.mpr ⟨huv,hu⟩)
  have hiu : i ≠ u := by
    intro h
    exact huw ((τ.apply_symm_apply u).symm.trans ((congrArg τ h).trans he))
  let σ := τ * swap i v
  have hσ : σ ∈ cyclesOn U := extend_mem_cyclesOn hτ hi hv
  have hs : σ u = w := by
    unfold σ
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hiu.symm huv,he]
  have h : σ v = u := by
    unfold σ
    rw [Perm.mul_apply,swap_apply_right]
    exact τ.apply_symm_apply u
  simpa only [h] using witness_essential hu hσ (by rw [hs]; exact ha) hv z

end QGCT.Gap.Slices.Cut.Hamilton
