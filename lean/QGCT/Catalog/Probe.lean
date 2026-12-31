module

public import QGCT.Catalog.Target
public import QGCT.Catalog.UnarySharp
public import QGCT.Separation.Prices

/-!
# The exact support needed to test a prescribed singleton

A query specifies the true shared cost of a requested pool. A positive
lower bound on an arbitrary legal price of a hard singleton can be
deduced precisely when one of twelve pools is queried. One such query
already determines its price to within four gates.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse Cslib.Complexity Cslib.Encoding

variable {S : Pool m} {f : BooleanFunction m} {D : Set (Pool m)}

/-- True costs are prescribed only on the tested pools. -/
def Observed (D : Set (Pool m)) (p : Price m) := ∀ S ∈ D, p.value S = poolCost S

def Tests (D : Set (Pool m)) (f : BooleanFunction m) := (D ∩ face f).Nonempty

theorem test_recovers (h : Tests D f) (p : Price m) (hp : Observed D p) :
    complexity interpretation (single f) ≤ p.value {f} + 4 := by
  obtain ⟨S,hS,hs⟩ := h
  have hu := face_lower (optimalPrice m) hs
  have hv := face_upper p hs
  rw [optimalPrice_singleton] at hu
  rw [hp S hS] at hv
  change _ ≤ poolCost S + 1 at hu
  omega

theorem missing_observed (h : ¬Tests D f) (k : ℕ) : Observed D (target f k) :=
  fun _ hs => target_else _ _ (fun ht => h ⟨_,hs,ht⟩)

theorem test_iff (D : Set (Pool m)) (hf : 4 < complexity interpretation (single f)) :
    (∀ p : Price m, Observed D p → 0 < p.value {f}) ↔ Tests D f := by
  constructor
  · intro hp
    by_contra hn
    have hu := hp _ (missing_observed hn 0)
    rw [target_self] at hu
    omega
  intro h p hp
  have := test_recovers h p hp
  omega

theorem no_inputs (hm : 2 ≤ m) (f : BooleanFunction m) :
    ¬Tests {S : Pool m | inputs m ⊆ S} f := by
  rintro ⟨S,hs,hu⟩
  exact inputs_not_simple hm ⟨f,Set.Subset.trans hs ((face_iff _ _).mp hu).1⟩

/-- In particular every actual program-availability query can be
answered exactly while the prescribed target is free. -/
theorem no_programs (hm : 2 ≤ m) (f : BooleanFunction m) :
    (target f 0).value {f} = 0 ∧
      ∀ k (P : Program signature m k),
        (target f 0).value (available interpretation P) = poolCost (available interpretation P) :=
  ⟨(target_self _ _).trans (min_zero _),fun _ _ =>
    missing_observed (no_inputs hm f) _ _ (inputs_subset_available _)⟩

def testedCost (D : (m : ℕ) → Set (Pool m)) (L : Language Bool) (m : ℕ) :=
  if Tests (D m) (L.slice m) then complexity interpretation (single (L.slice m)) else 0

/-- Exact language-level characterization of the profile obstruction. -/
theorem observed_iff (D : (m : ℕ) → Set (Pool m)) (L : Language Bool) :
    (∃ p : Prices, (∀ m, Observed (D m) (p m)) ∧ PolynomiallyBounded (slicePrice p L)) ↔
      PolynomiallyBounded (testedCost D L) := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hu : PolynomiallyBounded (fun m => slicePrice p L m + 4) := by fun_prop
    apply hu.mono_of_le
    intro m
    rw [testedCost]
    split
    · exact test_recovers (by assumption) _ (hp m)
    exact Nat.zero_le _
  intro h
  let p : Prices := fun m =>
    if Tests (D m) (L.slice m) then optimalPrice m else target (L.slice m) 0
  refine ⟨p,fun m => ?_,?_⟩
  · unfold p
    split
    · exact fun _ _ => rfl
    exact missing_observed (by assumption) _
  have he : slicePrice p L = testedCost D L := by
    funext m
    unfold p slicePrice testedCost
    dsimp only
    split
    · exact optimalPrice_singleton _
    exact (target_self _ _).trans (min_zero _)
  rwa [he]

end Unary

end QGCT.Catalog
