module

public import QGCT.Masking.Interpolation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Avoiding large traces of a polynomial graph

Given finite sets of positions, each position prescribing a value at
a specified argument, choose one polynomial which agrees at few distinct
arguments in every set. Any violating list of k+1 positions determines
the polynomial uniquely. This direct count allows an arbitrary family
of tests and sums the corresponding powers of their individual sizes.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset

namespace QGCT.Masking

namespace Positions

variable {X Y I K : Type*} [DecidableEq Y] [Field K] {k : ℕ}

theorem evaluations_injective [Fintype K] {u : Fin k → K} (hu : Function.Injective u) :
    Function.Injective (fun z : Fin k → K => fun i => evaluate z (u i)) := by
  apply Finite.injective_iff_surjective.mpr
  intro v
  obtain ⟨z,hz⟩ := exists_evaluate_eq u le_rfl (Function.extend u v (fun _ => 0))
  exact ⟨z,funext fun i => (hz i).trans (hu.extend_apply _ _ i)⟩

variable [DecidableEq K]

def exposed (arg : X → Y) (embed : Y → K) (value : X → K) (z : Fin k → K)
    (D : Finset X) : Finset Y :=
  (D.filter fun x => evaluate z (embed (arg x)) = value x).image arg

@[simp] theorem mem_exposed {arg : X → Y} {embed : Y → K} {value : X → K}
    {z : Fin k → K} {D : Finset X} {y : Y} :
    y ∈ exposed arg embed value z D ↔
      ∃ x ∈ D, evaluate z (embed (arg x)) = value x ∧ arg x = y := by
  simp [exposed,and_assoc]

theorem exposed_large {arg : X → Y} {embed : Y → K} (hi : Function.Injective embed)
    {value : X → K} {z : Fin k → K} {D : Finset X}
    (h : k ≤ (exposed arg embed value z D).card) :
    ∃ xs : Fin k → D, Function.Injective (fun i => embed (arg (xs i))) ∧
      ∀ i, evaluate z (embed (arg (xs i))) = value (xs i) := by
  let U := exposed arg embed value z D
  let e : Fin k ↪ U := (Fin.castLEEmb h).trans U.equivFin.symm.toEmbedding
  have he (i : Fin k) : ∃ x : D, evaluate z (embed (arg x)) = value x ∧ arg x = (e i).val := by
    obtain ⟨x,hx,ha,hb⟩ := mem_exposed.mp (e i).property
    exact ⟨⟨x,hx⟩,ha,hb⟩
  choose xs ha hb using he
  refine ⟨xs,?_,ha⟩
  intro i j hij
  apply e.injective
  exact Subtype.ext ((hb i).symm.trans ((hi hij).trans (hb j)))

variable [Fintype I] [Fintype K]

theorem graph_avoidance (D : I → Finset X) (arg : X → Y) (embed : Y → K)
    (hi : Function.Injective embed) (value : X → K)
    (hc : ∑ i, (D i).card^(k+1) < (Fintype.card K)^(k+1)) :
    ∃ z : Fin (k+1) → K, ∀ i, (exposed arg embed value z (D i)).card ≤ k := by
  classical
  by_contra! h
  let Code := Σ i : I, Fin (k+1) → D i
  let points (c : Code) (j : Fin (k+1)) : X := c.2 j
  have encode (z : Fin (k+1) → K) : ∃ c : Code,
      Function.Injective (fun j => embed (arg (points c j))) ∧
      ∀ j, evaluate z (embed (arg (points c j))) = value (points c j) := by
    obtain ⟨i,hi'⟩ := h z
    obtain ⟨xs,hx,he⟩ := exposed_large hi hi'
    exact ⟨⟨i,xs⟩,hx,he⟩
  choose code hInj hVal using encode
  have he : Function.Injective code := by
    intro z z' hz
    have hv := hVal z'
    rw [← hz] at hv
    exact evaluations_injective (hInj z) (funext fun i => (hVal z i).trans (hv i).symm)
  apply hc.not_ge
  simpa [Code,Fintype.card_sigma,Fintype.card_fun] using Fintype.card_le_of_injective code he

end Positions

end QGCT.Masking
