module

public import QGCT.Gap.SpectrumAssign

/-!
# The comparison between feasible scales and tight covers

Checking the remaining triangles proves the sufficiency
direction for all demands, including zero.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate Separate.Chain

namespace Table

variable {D : Table k} {v : Pairs (Size k)}

namespace Plan.Fits

variable {A : Plan D N} (h : A.Fits v)
include h

theorem initial : N ≤ (start k).load v := by
  have he := h.primary (0,true)
  rw [A.initial] at he
  simp only [start,Face.load]
  unfold amount at he
  omega

theorem high (r : Fin k) : N ≤ (upper r).load v := by
  rw [high_sum]
  exact (A.row r).ge.trans
    (Nat.add_le_add (Nat.add_le_add (h.upper_side (r,0)).1 (h.upper_side (r,1)).1)
      (h.upper_side (r,2)).1)

theorem low_first (p : Cell k) : N ≤ (D.lowTest p).load v := by
  have hl : A.weight p ≤ num v (lo p) (arm (opposite (D.pick p))) := (h.lower_link p).2.1
  have hu := h.primary (opposite (D.pick p))
  have he := A.complement (D.pick p)
  simp only [lowTest,Face.load]
  rw [num_symm v (arm _) (hub k)]
  unfold Plan.weight at hl
  unfold amount at hu
  omega

theorem low_last (p : Cell k) : N ≤ (lowerLast p).load v := by
  have hl : N - A.weight p ≤ num v (lo p) (ltap p) := (h.lower_link p).1
  have hu := h.main_side p
  simp only [lowerLast,Face.load]
  unfold lowSide at hu
  omega

theorem high_first (p : Cell k) : N ≤ (D.highTest p).load v := by
  have hl : N - A.weight p ≤ num v (hi p) (arm (D.pick p)) := (h.upper_link p).2.1
  have hu := h.primary (D.pick p)
  simp only [highTest,Face.load]
  rw [num_symm v (arm _) (hub k)]
  unfold Plan.weight at hl
  unfold amount at hu
  omega

theorem high_last (p : Cell k) : N ≤ (upperLast p).load v := by
  have hl : N - A.weight p ≤ num v (hi p) (htip p) := (h.upper_side p).2.1
  have hu : A.weight p ≤ num v (hi p) (htap p) := (h.upper_link p).1
  simp only [upperLast,Face.load]
  omega

theorem tests (i : Extra k) : N ≤ (D.test i).load v := by
  rcases i with a | r | ⟨p,j⟩
  · exact h.initial
  · exact h.high r
  fin_cases j
  · exact h.low_first p
  · exact h.low_last p
  · exact h.high_first p
  exact h.high_last p

theorem cover : Covers D.family N v := by
  intro T ht
  rcases mem_union.mp ht with ht | ht
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [Face.count]
    exact (A.total i).symm.le.trans (h i).lower
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  rw [Face.count]
  exact h.tests i

end Plan.Fits

theorem exact_iff :
    (∃ v, Exact D N v) ↔ D.system.Accepts N := by
  refine ⟨fun ⟨v,hv⟩ => hv.accepts,?_⟩
  rintro ⟨t,ht⟩
  let A : Plan D N := ⟨t,ht⟩
  obtain ⟨u,hu,h⟩ := deliver D.block A.allocation A.total
  exact ⟨u,Plan.Fits.cover h,hu.le⟩

end Table

end QGCT.Gap.Cover.Spectrum
