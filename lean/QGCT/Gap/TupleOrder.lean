module

public import QGCT.Gap.TupleFlatten
public import Mathlib.Data.Fintype.Perm

/-!
# Counting unordered pools with all their distinct orderings

A pool of 2^d distinct outputs has exactly one ordering for
each permutation of the address space. Multiplying the size
of a family by this factorial gives a lower transfer test
that can be applied to the unlabelled collection itself.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {c s D : ℕ} {U : Set (Pool n)}

def UniformWidth (d : ℕ) (U : Set (Pool n)) := ∀ S ∈ U, S.ncard = 2^d

def enum (h : UniformWidth d U) (S : U) : BitString d ≃ S.val :=
  Fintype.equivOfCardEq (by
    rw [rows,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,h S.val S.property])

def ordering (h : UniformWidth d U) (z : U × Equiv.Perm (BitString d)) : Table n d :=
  fun i => (enum h z.1 (z.2 i)).val

@[simp] theorem ordering_range (h : UniformWidth d U) (z : U × Equiv.Perm (BitString d)) :
    Set.range (ordering h z) = z.1.val := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact (enum h z.1 (z.2 i)).property
  intro hf
  exact ⟨z.2.symm ((enum h z.1).symm ⟨f,hf⟩),by simp [ordering]⟩

theorem ordering_injective (h : UniformWidth d U) : Function.Injective (ordering h) := by
  rintro ⟨S,p⟩ ⟨T,q⟩ he
  have hst : S = T := Subtype.ext (by
    simpa only [ordering_range] using congrArg Set.range he)
  subst T
  exact Prod.ext rfl (Equiv.ext fun i => (enum h S).injective (Subtype.ext (congrFun he i)))

theorem ordering_count (h : UniformWidth d U) :
    (Set.range (ordering h)).ncard = U.ncard * (2^d).factorial := by
  rw [Set.ncard_range_of_injective (ordering_injective h),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_perm,rows,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem unlabelled (h : UniformWidth d U) (hm : n+d+1 ≤ s) (hs : s ≤ 2^D)
    (hc : 2^((D+8)*s) < U.ncard * (2^d).factorial) :
    ∃ S ∈ U, ∃ v : Table n d, Set.range v = S ∧ s < gates (flatten v) ∧
      maximumPrice {flatten v} ≤ maximumPrice S + fee d ∧
      ∀ N, batchCost {flatten v} N ≤ batchCost S N + N*fee d := by
  rw [← ordering_count h] at hc
  obtain ⟨_,⟨z,rfl⟩,hg,hp,hb⟩ := finite_transfer _ hm hs hc
  rw [ordering_range] at hp hb
  exact ⟨_,z.1.property,_,ordering_range h z,hg,hp,hb⟩

theorem unlabelled_typical (h : UniformWidth d U)
    (hc : (exceptional c (n+d)).ncard < U.ncard * (2^d).factorial) :
    ∃ S ∈ U, ∃ v : Table n d, Set.range v = S ∧ Typical c (flatten v) := by
  rw [← ordering_count h] at hc
  obtain ⟨_,⟨z,rfl⟩,ht⟩ := popular _ hc
  exact ⟨_,z.1.property,_,ordering_range h z,ht⟩

end QGCT.Gap.Tuple
