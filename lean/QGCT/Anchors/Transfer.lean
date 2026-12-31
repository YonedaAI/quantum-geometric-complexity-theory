module

public import QGCT.Anchors.Faults
public import QGCT.Joint.Obstruction

/-!
# One family forces ternary contradictions, query cost and the geometric price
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
variable {s : ℕ}

theorem imposed (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (h : Threshold f (span d) k) (hk : k+2 ≤ d) :
    ∃ B : Bundle f d (2^(d-k-2)),
      Joint.Pressure K p v u w f (span d) B.color (d-k-2) ∧
      ∀ E : Finset Word, 2^(d-k-2) ≤ (B.spared E).card + E.card ∧
      ∀ (g : Word → Bool), Calibrated {x | g x = true} →
        (∀ x, x.length = span d → x ∉ E → g x = f x) →
        ∀ i ∈ B.spared E, ∃ x y z, B.Failure E i g x y z := by
  obtain ⟨B⟩ := bundle h hk
  refine ⟨B,?_,fun E => ⟨B.count E,?_⟩⟩
  · have hp := Joint.pressure (x:=u) (y:=w) K p hv (B.cloud (by positivity))
    simpa only [Bundle.cloud,B.off] using hp
  intro g hc hg i hi
  have hx : source (B.pos i) ∉ E := B.untouched hi (.inl ⟨links d,rfl⟩)
  have hy : source (B.neg i) ∉ E := B.untouched hi (.inr ⟨links d,rfl⟩)
  apply Bundle.failure (by omega) hi hc
  rw [hg _ (source_size _) hx,hg _ (source_size _) hy,B.on,B.off]

/-- A different completion can be used for each pair. Only agreement
within pairs matters. In particular either orientation of the bit works. -/
theorem pairwise (B : Bundle f d s) (hd : 0 < d) (E : Finset Word)
    (g : Fin s → Word → Bool) (hc : ∀ i, Calibrated {x | g i x = true})
    (he : ∀ i ∈ B.spared E, g i (source (B.pos i)) = g i (source (B.neg i))) :
    ∀ i ∈ B.spared E, ∃ x y z, B.Failure E i (g i) x y z :=
  fun i hi => Bundle.failure hd hi (hc i) (he i hi)
end QGCT.Anchors
