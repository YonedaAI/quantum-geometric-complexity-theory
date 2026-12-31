module

public import QGCT.Catalog.Translations
public import QGCT.Catalog.Density

/-!
# At least half of all subsets have connecting walks

For every possible four-tuple of truth tables, demand a connecting walk
if there is a legal three-step path. Disjoint translations make a failed
demand sufficiently rare for a union bound over all four-tuples.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

abbrev Walk (m : ℕ) := BooleanFunction m × BooleanFunction m × BooleanFunction m × BooleanFunction m

def bad (Q : Family m) (w : Walk m) : Set (Pool m) :=
  {R | Edge Q w.1 w.2.1 ∧ Edge Q w.2.1 w.2.2.1 ∧ Edge Q w.2.2.1 w.2.2.2 ∧
    ¬ Bridge Q R w.1 w.2.2.2}

theorem walk_card (m : ℕ) :
    2 * Fintype.card (Walk m) = 2 ^ (4*2^m+1) := by
  simp only [Walk,Fintype.card_prod,BooleanFunction,BitString,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  rw [Nat.pow_succ, Nat.pow_mul', Nat.mul_comm 2]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

theorem bad_small (h : Rich Q k) (hk : 12 * (4*2^m+1) ≤ k) (w : Walk m) :
    Fintype.card (bad Q w) * 2^(4*2^m+1) ≤ Fintype.card (Pool m) := by
  by_cases hn : (bad Q w).Nonempty
  · obtain ⟨R,h₁,h₂,h₃,_⟩ := hn
    obtain ⟨P,hd,hs,hp⟩ := h.paths h₁ h₂ h₃
    have hu : bad Q w ⊆ Packing.Avoid P :=
      fun T ht i hi => ht.2.2.2 (hp i T hi)
    exact (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective
      (Set.inclusion hu) (Set.inclusion_injective hu))).trans
        (Packing.rare hd hs (by rw [Fintype.card_fin];exact hk))
  rw [Set.not_nonempty_iff_eq_empty.mp hn]
  simp

theorem linked_count (h : Rich Q k) (hk : 12 * (4*2^m+1) ≤ k) :
    Fintype.card (Pool m) ≤ 2 * Fintype.card {R : Pool m // Linked Q R} := by
  have hs : Packing.Good (bad Q) = {R : Pool m | Linked Q R} := by
    ext R
    constructor
    · intro hu f g u v h₁ h₂ h₃
      by_contra hn
      exact hu (f,g,u,v) ⟨h₁,h₂,h₃,hn⟩
    rintro hr ⟨f,g,u,v⟩ ⟨h₁,h₂,h₃,hn⟩
    exact hn (hr f g u v h₁ h₂ h₃)
  have hc := Packing.density (bad Q) (walk_card m).le (bad_small h hk)
  rw [hs] at hc
  exact hc

end Moves

end QGCT.Catalog
