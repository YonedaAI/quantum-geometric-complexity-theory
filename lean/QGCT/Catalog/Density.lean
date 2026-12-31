module

public import QGCT.Catalog.Packing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneous finite hitting estimates

Twelve disjoint tests of size at most four save one bit in the number
of avoiding assignments. A finite union bound gives one common family
of subsets satisfying all tests at once.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Packing

variable {X I : Type*} [Fintype X] [Fintype I]

theorem decay {n d : ℕ} (h : 12*d ≤ n) : 15^n * 2^d ≤ 16^n := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul, Nat.mul_right_comm,
    ← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d) (Nat.pow_le_pow_left (by decide) e)

theorem rare {P : I → Set X} {d : ℕ}
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hs : ∀ i, (P i).ncard ≤ 4) (h : 12*d ≤ Fintype.card I) :
    Fintype.card (Avoid P) * 2^d ≤ Fintype.card (Set X) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16 ^ Fintype.card I from Nat.pow_pos (by decide))
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ (avoidance P hd hs)).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (decay h)

def Good (bad : I → Set X) := {x | ∀ i, x ∉ bad i}

theorem union_bound (bad : I → Set X) :
    Fintype.card X ≤ Fintype.card (Good bad) + ∑ i, Fintype.card (bad i) := by
  let f : Good bad ⊕ (Σ i, bad i) → X := Sum.elim Subtype.val (fun t => t.2.val)
  have hf : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ Good bad
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    have hb : ∃ i, x ∈ bad i := by
      by_contra hn
      exact hx (fun i hi => hn ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hb
    exact ⟨.inr ⟨i,x,hi⟩,rfl⟩
  simpa only [Fintype.card_sum, Fintype.card_sigma] using Fintype.card_le_of_surjective f hf

theorem density (bad : I → Set X) {d : ℕ}
    (hs : 2 * Fintype.card I ≤ 2^d)
    (hb : ∀ i, Fintype.card (bad i) * 2^d ≤ Fintype.card X) :
    Fintype.card X ≤ 2 * Fintype.card (Good bad) := by
  let s := ∑ i, Fintype.card (bad i)
  have hu : s * 2^d ≤ Fintype.card I * Fintype.card X := by
    unfold s
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (g := fun _ => Fintype.card X) (fun i _ => hb i)).trans
      (by simp)
  have hh : 2*s ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^d from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm (Fintype.card X)]
    exact Nat.mul_le_mul_right _ hs
  have hc : Fintype.card X ≤ Fintype.card (Good bad) + s := union_bound bad
  omega

end Packing

end QGCT.Catalog
