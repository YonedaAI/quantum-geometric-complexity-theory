module

public import QGCT.Continuum.Stone
public import Mathlib.Topology.ContinuousMap.Ideals

/-!
# Endpoint ideals for the three infinitesimal directions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

def ZeroEnds (p : Profile) := p left = 0 ∧ p right = 0

theorem endpoints {t : Site} (h : envelope t = 0) : t = left ∨ t = right := by
  have hh : mix t = 0 := h
  have he := mix_sq t
  rw [hh,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · exact Or.inl (Subtype.ext (sq_eq_zero_iff.mp h))
  right
  apply Subtype.ext
  change t.val = 1
  nlinarith [t.property.1]

theorem principal {p u : Profile} (h : ZeroEnds p)
    (hu : ∀ t, u t = 0 → envelope t = 0)
    {S : Set Profile} (hs : IsClosed S) (hm : ∀ q, u*q ∈ S) : p ∈ S := by
  let J := Ideal.span ({u} : Set Profile)
  have hh : p ∈ ContinuousMap.idealOfSet ℝ (ContinuousMap.setOfIdeal J) := by
    apply ContinuousMap.mem_idealOfSet.mpr
    intro t ht
    have he := (ContinuousMap.notMem_setOfIdeal.mp ht)
      (f := u) (Ideal.subset_span (Set.mem_singleton u))
    rcases endpoints (hu t he) with rfl|rfl
    · exact h.1
    exact h.2
  rw [ContinuousMap.idealOfSet_ofIdeal_eq_closure] at hh
  have hsub : (J : Set Profile) ⊆ S := by
    intro f hf
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hf
    exact hm q
  exact closure_minimal hsub hs hh

theorem horizontals {p : Profile} (h : ZeroEnds p) (z : ℂ) :
    Access closed (horizontal p z) := by
  apply plane c_nonzero
  apply principal h (u := envelope) (fun _ => id) closed_drive
  intro q
  rw [mul_comm]
  exact multiply (initial_plane c) q

theorem verticals {p : Profile} (h : ZeroEnds p) : Access closed (vertical p) := by
  apply principal h (u := envelope*envelope)
    (fun t he => by change envelope t * envelope t = 0 at he; exact (mul_eq_zero.mp he).elim id id)
    ((closed_access stable).preimage vertical_continuous)
  intro q
  rw [mul_assoc,mul_comm envelope q]
  exact (drive_split (multiply (initial_plane c) q)).2

end QGCT.Continuum
