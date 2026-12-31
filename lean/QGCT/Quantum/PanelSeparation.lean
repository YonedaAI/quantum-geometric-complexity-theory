module

public import QGCT.Quantum.PanelRestriction

/-!
# The two graph predicates disagree in both directions

Two ordinary vertices are forced into the same collector on every
programmed graph, which excludes a spanning cycle. Conversely a
bare spanning cycle never has a vertex of the required high degree.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

open QGCT.Quantum.Shield

variable {X : Finset (Fin m)} {r s : Fin 6} {t : Fin 6 → Fin m}

namespace Layout

variable (L : Layout X) (ht : ∀ i, t i ∈ X)
include ht

lemma only_collector (hv : v ∉ X ∪ L.H ∪ L.D ∪ {L.c})
    (he : L.graph t x (edge v u) = true) : u = L.c := by
  simp only [mem_union,mem_singleton,not_or] at hv
  rcases (L.arc_iff _ _ _ _).mp he with h|⟨r,e,_⟩|⟨r,_,h|h⟩|⟨_,h|h⟩
  · exact (hv.1.1.1 h.1).elim
  · exact (hv.1.1.2 (e.symm ▸ L.mem r)).elim
  · exact (hv.1.1.1 (h.symm ▸ ht r)).elim
  · exact (hv.1.2 (L.aux_sub _ h)).elim
  · exact h.2
  exact (hv.2 h.1).elim

theorem rejects (hm : X.card+20 ≤ m) (x) :
    directedHamiltonian m (L.graph t x) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨ρ,_,hρ⟩ := directedHamiltonian_iff.mp he
  obtain ⟨u,v,ne,hu,hv⟩ := L.extra hm
  exact ne (ρ.injective ((L.only_collector ht hu (hρ u)).trans
    (L.only_collector ht hv (hρ v)).symm))

end Layout

theorem false_positive (hm : 22 ≤ m) :
    ∃ x, accept m x = true ∧ directedHamiltonian m x = false := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ne : a ≠ b := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  let X := ({a,b} : Finset (Fin m))
  have he : X.card+20 ≤ m := by rw [show X.card = 2 from card_pair ne];omega
  obtain ⟨L⟩ := layout he
  let t : Fin 6 → Fin m := ![a,b,a,b,a,b]
  have ht (i) : t i ∈ X := by
    fin_cases i <;> first | exact mem_insert_self _ _ | exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨_,?_,L.rejects ht he (fun _ => true)⟩
  exact (L.evaluates ht he ne ne ne _).trans rfl

theorem bounded_degree (h : ∀ v, (neighbors false v x).card < m-11) : test m x = false := by
  have hr (p q) : readArc p q x = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨v,hv,_⟩ := read_iff.mp he
    obtain ⟨u,_,hu,_⟩ := label_iff.mp hv
    have := (hub_iff.mp hu).1
    have := h u
    omega
  simp [test,hr]

theorem sparse_cycle (hm : 13 ≤ m) :
    ∃ x, ((∀ v, (neighbors false v x).card < m-11) ∧
      (∀ v, (neighbors false v (reverse x)).card < m-11)) ∧ directedHamiltonian m x = true := by
  obtain ⟨ρ,hρ,_⟩ := (univ : Finset (Fin m)).exists_cycleOn
  let x : BitString (m*m) := fun e => decide (
    (finProdFinEquiv.symm e).2 = ρ (finProdFinEquiv.symm e).1)
  have he (v u) : x (edge v u) = true ↔ u = ρ v := by
    simp only [x,edge,Equiv.symm_apply_apply,decide_eq_true_eq]
  refine ⟨x,?_,directedHamiltonian_iff.mpr ⟨ρ,by simpa using hρ,fun i => (he _ _).mpr rfl⟩⟩
  have hf (v) : (neighbors false v x).card < m-11 := by
    refine lt_of_le_of_lt (card_le_one.mpr ?_) (by omega)
    exact fun a ha b hb => ((he v a).mp (mem_neighbors.mp ha).2).trans
      ((he v b).mp (mem_neighbors.mp hb).2).symm
  have hr (v) : (neighbors false v (reverse x)).card < m-11 := by
    rw [reverse_neighbors]
    refine lt_of_le_of_lt (card_le_one.mpr ?_) (by omega)
    exact fun a ha b hb => ρ.injective (((he a v).mp (mem_neighbors.mp ha).2).symm.trans
      ((he b v).mp (mem_neighbors.mp hb).2))
  exact ⟨hf,hr⟩

theorem false_negative (hm : 13 ≤ m) :
    ∃ x, accept m x = false ∧ directedHamiltonian m x = true := by
  obtain ⟨x,⟨hf,hr⟩,hh⟩ := sparse_cycle hm
  exact ⟨x,by simp [accept,bounded_degree hf,bounded_degree hr],hh⟩

end QGCT.Quantum.Panel
