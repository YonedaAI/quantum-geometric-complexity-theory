module

public import QGCT.Cycles.SatCloudSymmetry

/-!
# Odd parity in every ten successive lengths under paired constraints

All non-fixed raw words cancel. On the fixed words every decoded
literal uses variable zero, and a clause is true exactly when one
of its signs is positive. The recurrence now counts actual SAT.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

variable {H : (ℕ → Bool) → Prop}

theorem accept_bare (w : Word) (h : accept w = true) : packed bare w = true := by
  by_contra h'
  have hm : packed negative w ≠ true :=
    fun hn => h' ((packed_true ..).mpr fun s hs =>
      (Bool.and_eq_true_iff.mp ((packed_true ..).mp hn s hs)).1)
  rw [accept,Bool.eq_false_iff.mpr h',Bool.eq_false_iff.mpr hm] at h
  exact Bool.false_ne_true h

theorem packed_fixed (x : Word) (h : packed accept x = true) : pairNames x = x := by
  rw [paired_fixed,packed_true]
  exact fun w hw => accept_bare _ ((packed_true ..).mp h _ hw)

theorem bare_literal (τ : ℕ → Bool) (ht : τ 0 = true) (s : Word) (hs : bare s = true) :
    Literal.eval τ (lit s) = true ↔ (lit s).2 = true := by
  have he : (lit s).1 = 0 := by
    change ofBits (undelimit s) = 0
    rw [bare,decide_eq_true_iff] at hs
    rw [hs]
    rfl
  simp [Literal.eval,he,ht]

theorem bare_clause (τ : ℕ → Bool) (ht : τ 0 = true) (w : Word) (hw : packed bare w = true) :
    Clause.eval τ (clause w) = true ↔ accept w = true := by
  have hh := (packed_true ..).mp hw
  have he : accept w = true ↔ packed negative w ≠ true := by
    rw [accept,hw]
    cases packed negative w <;> decide
  rw [he,ne_eq,packed_true]
  constructor
  · intro h h'
    obtain ⟨l,hl,ht'⟩ := List.any_eq_true.mp h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    have hp := (bare_literal τ ht s (hh _ hs)).mp ht'
    have hn := (Bool.and_eq_true_iff.mp (h' _ hs)).2
    rw [hp] at hn
    contradiction
  intro h
  push Not at h
  obtain ⟨s,hs,hh'⟩ := h
  have hp : (lit s).2 = true := by
    rw [negative,hh s hs,Bool.true_and] at hh'
    simpa using hh'
  exact List.any_eq_true.mpr ⟨lit s,List.mem_map_of_mem hs,(bare_literal τ ht s (hh _ hs)).mpr hp⟩

theorem fixed_formula (τ : ℕ → Bool) (ht : τ 0 = true) (x : Word) (hx : pairNames x = x) :
    CNF.eval τ (formula x) = true ↔ packed accept x = true := by
  have hh := (packed_true ..).mp ((paired_fixed x).mp hx)
  rw [packed_true,parse,CNF.eval_eq_true_iff]
  constructor
  · exact fun h w hw => (bare_clause τ ht w (hh _ hw)).mp (h _ (List.mem_map_of_mem hw))
  intro h C hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact (bare_clause τ ht w (hh _ hw)).mpr (h _ hw)

theorem Symmetric.reduced (h : Symmetric H) (x : Word) (hx : pairNames x = x) :
    conditioned H x = packed accept x := by
  rw [Bool.eq_iff_iff,conditioned,decide_eq_true_iff]
  constructor
  · rintro ⟨τ,hτ,ht⟩
    exact (fixed_formula τ (h.first τ hτ).1 x hx).mp ht
  intro he
  obtain ⟨τ,hτ⟩ := h.nonempty
  exact ⟨τ,hτ,(fixed_formula τ (h.first τ hτ).1 x hx).mpr he⟩

theorem Symmetric.parity (h : Symmetric H) (n : ℕ) :
    total n (conditioned H) = total n (packed accept) :=
  total_fixed n paired_length paired_twice _ _ h.invariant h.reduced packed_fixed

theorem symmetric_window (n : ℕ) (hn : 10 ≤ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ n ≤ k+9 ∧
      ∀ H, Symmetric H → total k (conditioned H) = 1 := by
  obtain ⟨k,hk,hu,ht,he⟩ := odd_suffix n hn
  exact ⟨k,hk,hu,ht,fun H h => (h.parity k).trans he⟩

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
