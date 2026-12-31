module

public import QGCT.Alignment.Match

/-!
# The extremal witnesses are encoded in the shuffle and its inverse
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

variable [Fintype I]

theorem fixed_iff (ho : g o = false) (hi : i ≠ o) :
    shuffle ho i = i ↔ g i = false := by
  constructor
  · intro e
    have h : source o g i i = true := by rw [matches_row ho i,e]; exact reference_at hi
    cases v : g i <;> simp_all [source]
  · intro e
    apply reference_injective o g
    rw [← matches_row]
    funext z
    simp [source,reference,hi,e]

theorem remains (ho : g o = false) (hi : i = o ∨ g i = true) :
    shuffle ho i = o ∨ g (shuffle ho i) = true := by
  by_contra! h
  have e := (fixed_iff ho h.1).mpr (Bool.eq_false_iff.mpr h.2)
  have eq : shuffle ho i = i := (shuffle ho).injective e
  rw [eq] at h
  exact hi.elim h.1 h.2

theorem decision (ho : g o = false) :
    shuffle ho o ≠ o ↔ ∃ j, g j = true := by
  rw [← reference_decision o g, ← matches_row, source_root]

theorem maximum (ho : g o = false) (h : ∃ j, g j = true) :
    IsGreatest {j | g j = true} (shuffle ho o) := by
  have hn := (decision ho).mpr h
  have eq : g = reference o g (shuffle ho o) := by rw [← matches_row, source_root]
  constructor
  · change g (shuffle ho o) = true
    exact (congrFun eq _).trans (reference_at hn)
  · intro j hj
    exact reference_le ((congrFun eq j).symm.trans hj)

theorem minimum (ho : g o = false) (h : ∃ j, g j = true) :
    IsLeast {j | g j = true} ((shuffle ho).symm o) := by
  let a := (shuffle ho).symm o
  have he : shuffle ho a = o := Equiv.apply_symm_apply _ _
  have hn : a ≠ o := by
    intro ha
    exact (decision ho).mpr h ((congrArg (shuffle ho) ha).symm.trans he)
  have hg : g a = true := by
    by_contra! hg
    exact hn (((fixed_iff ho hn).mpr (Bool.eq_false_iff.mpr hg)).symm.trans he)
  refine ⟨hg,?_⟩
  intro j hj
  apply le_of_not_gt
  intro hlt
  have h' : source o g a j = true := (source_active (.inr hg)).mpr ⟨hj, .inr hlt⟩
  rw [matches_row ho, he, reference_root] at h'
  contradiction
end QGCT.Alignment
