module

public import QGCT.Quantum.PanelLayout

/-!
# Directed address edges and their neighborhoods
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

variable (L : Layout X)

def Outside (t : Fin 6 → Fin m) (v u : Fin m) :=
  (∃ r, v = L.pole r ∧ u ∉ L.H ∧ u ∉ L.aux r) ∨
  (∃ r, u = L.pole r ∧ (v = t r ∨ v ∈ L.aux r)) ∨
  (v ∉ L.H ∧ ((v ≠ L.c ∧ u = L.c) ∨ (v = L.c ∧ u = t 0)))

open Classical in
def setting (t : Fin 6 → Fin m) : BitString (m*m) :=
  fun e => decide (L.Outside t (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2)

abbrev graph (t : Fin 6 → Fin m) (x : BitString (m*m)) :=
  splice X x (L.setting t)

lemma external (hv : v ∈ X) (hu : u ∈ X) : ¬ L.Outside t v u := by
  rintro (⟨r,rfl,_⟩ | ⟨r,rfl,_⟩ | ⟨_,⟨_,rfl⟩ | ⟨rfl,_⟩⟩)
  · exact L.outside r hv
  · exact L.outside r hu
  · exact L.c_out hu
  exact L.c_out hv

lemma arc_iff (x) (t) (v u) :
    L.graph t x (edge v u) = true ↔ (v ∈ X ∧ u ∈ X ∧ x (edge v u) = true) ∨ L.Outside t v u := by
  classical
  simp only [graph,splice,internal_iff]
  split
  · rename_i h
    simp [h.1,h.2,L.external (t:=t) h.1 h.2]
  rename_i h
  simp only [setting,edge,Equiv.symm_apply_apply,decide_eq_true_eq]
  exact ⟨Or.inr,fun e => e.resolve_left (fun ht => h ⟨ht.1,ht.2.1⟩)⟩

variable (ht : ∀ i, t i ∈ X)
include ht

lemma out_iff : L.graph t x (edge (L.pole r) u) = true ↔ u ∉ L.H ∧ u ∉ L.aux r := by
  rw [L.arc_iff]
  constructor
  · rintro (⟨h,_⟩|⟨i,he,h⟩|⟨i,_,h⟩|⟨h,_⟩)
    · exact (L.outside _ h).elim
    · exact (L.injective he).symm ▸ h
    · rcases h with h|h
      · exact (L.outside _ (h.symm ▸ ht i)).elim
      exact (L.mixed h (L.mem _)).elim
    exact (h (L.mem _)).elim
  exact fun h => Or.inr (Or.inl ⟨_,rfl,h⟩)

lemma in_iff : L.graph t x (edge v (L.pole r)) = true ↔ v = t r ∨ v ∈ L.aux r := by
  rw [L.arc_iff]
  constructor
  · rintro (⟨_,h,_⟩|⟨_,_,h,_⟩|⟨i,he,h⟩|⟨_,⟨_,h⟩|⟨_,h⟩⟩)
    · exact (L.outside _ h).elim
    · exact (h (L.mem _)).elim
    · exact (L.injective he).symm ▸ h
    · exact (L.c_off (h ▸ L.mem r)).elim
    exact (L.outside _ (h.symm ▸ ht 0)).elim
  exact fun h => Or.inr (Or.inr (Or.inl ⟨_,rfl,h⟩))

lemma out_set (r) (x) :
    neighbors false (L.pole r) (L.graph t x) = (L.H ∪ L.aux r)ᶜ := by
  ext v
  rw [mem_neighbors,arc]
  simp only [Bool.false_eq_true,↓reduceIte,L.out_iff ht,mem_compl,mem_union,not_or]
  exact and_iff_right_of_imp fun h he => h.1 (he.symm ▸ L.mem _)

lemma in_set (r) (x) :
    neighbors true (L.pole r) (L.graph t x) = insert (t r) (L.aux r) := by
  ext v
  simp only [mem_neighbors,arc,↓reduceIte,L.in_iff ht,mem_insert]
  refine and_iff_right_of_imp ?_
  rintro (e|h) hv
  · exact L.outside _ (hv ▸ e.symm ▸ ht r)
  exact L.mixed h (hv.symm ▸ L.mem _)

end Layout

end QGCT.Quantum.Panel
