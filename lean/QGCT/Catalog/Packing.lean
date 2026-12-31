module

public import QGCT.Catalog.Internal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting subsets that avoid many disjoint witnesses

If a subset contains none of H pairwise disjoint witnesses of size at
most four, its possible membership patterns shrink by a factor at most
(15/16)^H. The proof exchanges each restricted pattern with a fresh
unrestricted one. There is no independence assumption.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Packing

variable {X I : Type*}

variable (P : I → Set X)

def Avoid (P : I → Set X) : Set (Set X) := {R | ∀ i, ¬ P i ⊆ R}

abbrev Partial (A : Set X) := {U : Set A // U ≠ Set.univ}

def observe (R : Avoid P) (i : I) : Partial (P i) :=
  ⟨{x | x.val ∈ R.val},by
    intro he
    apply R.property i
    intro x hx
    have hu : (⟨x,hx⟩ : P i) ∈ {y : P i | y.val ∈ R.val} := by
      rw [he]
      exact Set.mem_univ _
    exact hu⟩

def write (R : Set X) (D : (i : I) → Set (P i)) : Set X :=
  {x | (x ∈ R ∧ ∀ i, x ∉ P i) ∨ ∃ i, ∃ h : x ∈ P i, (⟨x,h⟩ : P i) ∈ D i}

theorem read_write (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (R : Set X) (D : (i : I) → Set (P i)) (i : I) (x : P i) :
    x.val ∈ write P R D ↔ x ∈ D i := by
  constructor
  · rintro (⟨_,hu⟩|⟨j,hj,hv⟩)
    · exact False.elim (hu i x.property)
    have he : i = j := by
      by_contra hij
      exact Set.disjoint_left.mp (hd hij) x.property hj
    subst j
    exact hv
  exact fun hx => Or.inr ⟨i,x.property,hx⟩

theorem exchange (hd : Pairwise (fun i j => Disjoint (P i) (P j))) :
    Function.Injective (fun t : Avoid P × ((i : I) → Set (P i)) =>
      (write P t.1.val t.2,observe P t.1)) := by
  rintro ⟨R,D⟩ ⟨T,E⟩ he
  obtain ⟨hw,ho⟩ := Prod.mk.inj he
  apply Prod.ext
  · apply Subtype.ext
    ext x
    by_cases h : ∃ i, x ∈ P i
    · obtain ⟨i,hi⟩ := h
      have hu := congrArg (fun v : Partial (P i) => (⟨x,hi⟩ : P i) ∈ v.val) (congrFun ho i)
      exact Iff.of_eq hu
    have hn : ∀ i, x ∉ P i := not_exists.mp h
    have hu := Set.ext_iff.mp hw x
    simpa [write,hn] using hu
  funext i
  ext x
  exact (read_write P hd R.val D i x).symm.trans
    ((Set.ext_iff.mp hw x.val).trans (read_write P hd T.val E i x))

variable [Fintype X] [Fintype I]

theorem avoidance (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hs : ∀ i, (P i).ncard ≤ 4) :
    Fintype.card (Avoid P) * 16 ^ Fintype.card I ≤
      Fintype.card (Set X) * 15 ^ Fintype.card I := by
  have hq (i : I) : Fintype.card (Partial (P i)) * 16 ≤ Fintype.card (Set (P i)) * 15 := by
    have hn : Fintype.card (P i) ≤ 4 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hs _
    have hN : Fintype.card (Set (P i)) ≤ 16 := by
      rw [Fintype.card_set]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hn
    change Fintype.card {U : Set (P i) // ¬ U = Set.univ} * 16 ≤ _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hu := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hq i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_const,Finset.card_univ,← Fintype.card_pi,← Fintype.card_pi] at hu
  have hh := Fintype.card_le_of_injective _ (exchange P hd)
  rw [Fintype.card_prod, Fintype.card_prod] at hh
  have hp : 0 < Fintype.card ((i : I) → Set (P i)) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ∅⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_right_comm, Nat.mul_right_comm (Fintype.card (Set X))]
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hu

end Packing

end QGCT.Catalog
