module

public import QGCT.Quantum.ArcAveraging

/-!
# Transporting indexing restrictions on graph inputs

A permutation of arcs that sends spanning cycles to spanning cycles in
both directions preserves Hamiltonian existence. We use simultaneous
vertex relabeling and reversal of all edges.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open QGCT.BooleanSemantics

namespace QGCT.Quantum.ArcCut

variable {m : ℕ} {D : Finset (Fin (m * m))} {J : Type*}

/-- An indexing table in a graph communication matrix. Values assigned by
a party outside that party's part of the input are ignored by mix. -/
def Embeds (D : Finset (Fin (m * m))) (J : Type*) : Prop :=
  ∃ (x : (J → Bool) → BitString (m * m)) (y : J → BitString (m * m)),
    ∀ d i, directedHamiltonian m (mix D (x d) (y i)) = d i

theorem Embeds.restrict (h : Embeds D J) :
    ∃ (x : (J → Bool) → (↥D → Bool)) (y : J → (↥(Dᶜ) → Bool)),
      ∀ d i, splitRelation D (directedHamiltonian m) (x d) (y i) = d i := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨fun d k => x d k, fun i k => y i k, fun d i =>
    (splitRelation_mix D _ _ _).trans (h d i)⟩

theorem Embeds.reindex {L : Type*} (h : Embeds D J) (e : J ≃ L) : Embeds D L := by
  obtain ⟨x, y, h⟩ := h
  refine ⟨fun d => x (d ∘ e), fun i => y (e.symm i), fun d i => ?_⟩
  rw [h, Function.comp_apply, apply_symm_apply]

def pullCut (e : Perm (Arc m)) (D : Finset (Fin (m * m))) : Finset (Fin (m * m)) :=
  univ.filter fun k => finProdFinEquiv (e (finProdFinEquiv.symm k)) ∈ D

lemma mem_pullCut (e : Perm (Arc m)) (i j : Fin m) :
    finProdFinEquiv (i, j) ∈ pullCut e D ↔ finProdFinEquiv (e (i, j)) ∈ D := by
  simp only [pullCut, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

def pushGraph (e : Perm (Arc m)) (x : BitString (m * m)) : BitString (m * m) :=
  fun k => x (finProdFinEquiv (e.symm (finProdFinEquiv.symm k)))

lemma push_mix (e : Perm (Arc m)) (x y : BitString (m * m)) :
    pushGraph e (mix (pullCut e D) x y) = mix D (pushGraph e x) (pushGraph e y) := by
  funext k
  simp only [pushGraph, mix, pullCut, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

/-- Every spanning cycle remains a spanning cycle after applying e to its arcs. -/
def MapsCycles (e : Perm (Arc m)) : Prop :=
  ∀ σ : Perm (Fin m), σ.IsCycleOn Set.univ → ∃ τ : Perm (Fin m),
    τ.IsCycleOn Set.univ ∧ ∀ j, ∃ i, e (i, σ i) = (j, τ j)

theorem mapsCycles_reverse : MapsCycles (prodComm (Fin m) (Fin m)) := by
  intro σ hσ
  refine ⟨σ⁻¹, hσ.inv, fun j => ⟨σ.symm j, ?_⟩⟩
  simp [Perm.inv_def]

theorem mapsCycles_relabel (ρ : Perm (Fin m)) : MapsCycles (ρ.prodCongr ρ) := by
  intro σ hσ
  refine ⟨ρ * σ * ρ⁻¹, ?_, fun j => ⟨ρ.symm j, ?_⟩⟩
  · simpa using hσ.conj (g := ρ)
  · simp [Perm.inv_def]

theorem MapsCycles.push {e : Perm (Arc m)} (h : MapsCycles e) (x : BitString (m * m))
    (hx : directedHamiltonian m x = true) : directedHamiltonian m (pushGraph e x) = true := by
  obtain ⟨σ, hσ, hx⟩ := directedHamiltonian_iff.mp hx
  obtain ⟨τ, hτ, he⟩ := h σ hσ
  refine directedHamiltonian_iff.mpr ⟨τ, hτ, fun j => ?_⟩
  obtain ⟨i, hi⟩ := he j
  rw [← hi]
  simpa only [pushGraph, Equiv.symm_apply_apply] using hx i

theorem Embeds.transport {e : Perm (Arc m)} (h : Embeds (pullCut e D) J)
    (he : MapsCycles e) (hs : MapsCycles e.symm) : Embeds D J := by
  obtain ⟨x, y, h⟩ := h
  refine ⟨fun d => pushGraph e (x d), fun i => pushGraph e (y i), fun d i => ?_⟩
  rw [← push_mix, ← h d i]
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun hx => ?_, he.push _⟩
  have hinv (z : BitString (m * m)) : pushGraph e.symm (pushGraph e z) = z := by
    funext k
    simp only [pushGraph, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  simpa only [hinv] using hs.push _ hx

theorem Embeds.reverse (h : Embeds (reverseCut D) J) : Embeds D J :=
  Embeds.transport (e := prodComm _ _) h mapsCycles_reverse mapsCycles_reverse

theorem Embeds.relabel {ρ : Perm (Fin m)} (h : Embeds (pullCut (ρ.prodCongr ρ) D) J) : Embeds D J :=
  h.transport (mapsCycles_relabel ρ) (mapsCycles_relabel ρ.symm)

end QGCT.Quantum.ArcCut
