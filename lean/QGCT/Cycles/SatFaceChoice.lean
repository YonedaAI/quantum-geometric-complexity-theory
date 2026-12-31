module

public import QGCT.Cycles.SatDegreeWitness

/-!
# A fixed pair of polynomial languages sharing all small arithmetic profiles

Restrict both descriptions to the redundant SAT face. The reference
accepts that whole face. The selected comparison still forces arbitrary
fixed-degree failures on one sequence contained in the face.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

def onFace (D : Description) : Description where
  length := D.length
  check p := face p.1 && D.check p
  efficient := ComputableInPolyTime.bool_and.comp
    ((face_computable.comp (ComputableInPolyTime.fst _ _)).prod D.efficient)

theorem onFace_mem (D : Description) (x : List Bool) :
    x ∈ (onFace D).language ↔ face x = true ∧ x ∈ D.language := by
  rw [Description.accepts,Description.accepts]
  change (∃ w : List Bool, w.length = _ ∧ (face x && D.check (x,w)) = true) ↔ _
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨w,hw,hx,h⟩ => ⟨hx,w,hw,h⟩,fun ⟨hx,w,hw,h⟩ => ⟨w,hw,hx,h⟩⟩

theorem onFace_reference (x : List Bool) :
    x ∈ (onFace sat).language ↔ face x = true :=
  (onFace_mem ..).trans ⟨And.left,fun h => ⟨h,mem_on_face h⟩⟩

theorem onFace_poly : (onFace sat).language ∈ P encBits :=
  ⟨_,face_computable,onFace_reference⟩

theorem Fixed.filtered_poly (h : Fixed actual D m r d) :
    (onFace D).language ∈ P encBits := by
  obtain ⟨v,ht,hv,_⟩ := h.slices
  have hnot := ComputableInPolyTime.bool_not.comp ht
  have hp := ComputableInPolyTime.bool_and.comp
    (face_computable.prod (ComputableInPolyTime.bool_or.comp (parity_computable.prod hnot)))
  refine ⟨_,hp,fun x => ?_⟩
  refine (onFace_mem D x).trans ?_
  rw [hv,split_selected]
  change (face x = true ∧ x ∈ sat.language ∧
    (((!face x) || parityBit x) = true ∨ v x.length = false)) ↔
    (face x && (parityBit x || !v x.length)) = true
  cases hx : face x
  · simp
  simp [mem_on_face hx]

theorem Fixed.filtered_failure (h : Fixed actual D m r d) :
    disagrees actual (onFace D) d (m+r) := by
  intro i
  rw [onFace_mem,and_iff_right (show face (test actual (m+r) i) = true from marker_face _)]
  exact h.failure _

theorem Fixed.filtered_degree (h : Fixed actual D m r d) :
    (onFace D).language ∉ DTIME encBits (· ^ d) :=
  outside actual h.filtered_failure (h.start.trans (Nat.le_add_right ..))

theorem Fixed.filtered_diverges (h : Fixed actual D m r d) (K : Type*) [Field K] :
    QGCT.Catalog.Split.UniformCost.Diverges K (onFace D).language (· ^ d) :=
  divergence actual h.filtered_failure (h.start.trans (Nat.le_add_right ..)) K

theorem filtered_interchange {j : Fin (n+1)} (hj : freePosition j)
    (u : Pair (n+1) (n+1)) :
    face (List.ofFn u.1) = face (List.ofFn (interchange j u).1) := by
  unfold interchange
  split
  · exact (face_toggle u.1 hj).symm
  rfl

theorem onFace_rows (D : Description) (x w : BitString n) :
    rows (onFace D) n x w = (face (List.ofFn x) && rows D n x w) := rfl

theorem Fixed.filtered_mask (h : Fixed actual D m r d) {S : Finset (Fin n)}
    (hs : S.card < n/2-1) :
    matching (rows (onFace sat) n) (rows (onFace D) n) S := by
  obtain ⟨v,_,_,hr,_⟩ := h.slices
  rw [matching_iff]
  cases n with
  | zero => omega
  | succ n =>
    cases hv : v (n+1)
    · refine ⟨1,fun u => ⟨?_,fun _ _ => rfl⟩⟩
      rw [onFace_rows,onFace_rows,hr,hv]
      rfl
    obtain ⟨j,hj,hf⟩ := missing_free hs
    refine ⟨(interchange_involutive hf).toPerm,fun u => ⟨?_,fun i hi =>
      interchange_input j u (by rintro rfl; exact hj hi)⟩⟩
    rw [onFace_rows,onFace_rows,hr,hv]
    exact congrArg₂ Bool.and (filtered_interchange hf u) (interchange_value j hf u)

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem fixed_poly_pair (hm : 4 ≤ m) (r d : ℕ) :
    ∃ D : Description, Fixed actual D m r d ∧
      (onFace sat).language ∈ P encBits ∧ (onFace D).language ∈ P encBits ∧
      (onFace D).language ∉ DTIME encBits (· ^ d) ∧
      ∀ n, ∀ S : Finset (Fin n), S.card < n/2-1 →
        SimultaneousFrob h s (readout (rows (onFace sat) n))
          (readout (rows (onFace D) n)) (insertNone S) := by
  obtain ⟨D,hD⟩ := actual_fixed hm r d
  exact ⟨D,hD,onFace_poly,hD.filtered_poly,hD.filtered_degree,
    fun _ _ hs => (simultaneous_iff h s _ _ _).mpr (hD.filtered_mask hs)⟩

end Degree

end PrefixGeometry

end QGCT.Cycles
