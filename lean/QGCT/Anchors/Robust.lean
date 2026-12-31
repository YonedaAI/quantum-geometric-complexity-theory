module

public import QGCT.Anchors.Edited
public import QGCT.Joint.CostFloor

/-!
# All three lower bounds persist on one common family after sparse changes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]
open Consistency.Width

theorem stable (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (h : Threshold f (span d) k) (hk : k+2 ≤ d)
    {E : Finset Word} (he : 2^r + E.card ≤ 2^(d-k-2))
    {answer : Bool → Bool} {g : Word → Bool}
    (hg : ∀ x, x.length = span d → x ∉ E → g x = answer (f x)) :
    ∃ C : Bundle g d (2^r), Joint.Pressure K p v u w g (span d) C.color r ∧
      (Calibrated {x | g x = true} → ∃ X Y Z : Fin (2^r) → Word,
        (∀ i, C.Failure E i g (X i) (Y i) (Z i)) ∧
        ∀ i j, i ≠ j → List.Disjoint [X i,Y i,Z i] [X j,Y j,Z j]) := by
  obtain ⟨B⟩ := bundle h hk
  obtain ⟨C,_,hh⟩ := B.survivors E hg he
  refine ⟨C,?_,fun hc => ?_⟩
  · have hp := Joint.pressure (x:=u) (y:=w) K p hv (C.cloud (by positivity))
    simpa only [Bundle.cloud,C.off] using hp
  have clean (i : Fin (2^r)) : i ∈ C.spared E := by
    obtain ⟨j,hj,hu,hv'⟩ := hh i
    refine mem_filter.mpr ⟨mem_univ _,fun a ha hz => ?_⟩
    exact B.untouched hj (x:=a) (by simpa only [Bundle.region,hu,hv'] using hz) ha
  have obs (i : Fin (2^r)) := Bundle.failure (by omega : 0 < d) (clean i) hc
    ((C.on i).trans (C.off i).symm)
  choose X Y Z H using obs
  exact ⟨X,Y,Z,H,fun i j h => (H i).separate (H j) h⟩
end QGCT.Anchors
