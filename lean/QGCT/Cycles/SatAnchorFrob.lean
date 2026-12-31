module

public import QGCT.Cycles.SatAnchorDetect

/-!
# Sharp simultaneous Frobenius recognition with all witness marks allowed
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

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

def inputs (T : Finset (Coordinates n n)) := univ.filter fun i : Fin n => inputMark i ∈ T

theorem input_iff (T : Finset (Coordinates n n)) (i : Fin n) :
    i ∈ inputs T ↔ inputMark i ∈ T := by simp [inputs]

theorem joint_criterion (B : Description) (T : Finset (Coordinates n n)) :
    agrees (rows sat n) (rows (compare B) n) T ↔
      ¬(none ∈ T ∧ active B n ∧ covers n (inputs T)) := by
  constructor
  · rintro ⟨π,hπ⟩ ⟨ho,ha,hc⟩
    apply detects ha hc
    exact (matching_iff ..).mpr ⟨π,fun u =>
      ⟨hπ u none ho,fun i hi => hπ u (inputMark i) ((input_iff T i).mp hi)⟩⟩
  intro h
  by_cases ho : none ∈ T
  · by_cases ha : active B n
    · obtain ⟨π,hπ⟩ := missing B (fun hc => h ⟨ho,ha,hc⟩)
      refine ⟨π,?_⟩
      rintro u (_|i|i) hi
      · exact (hπ u).2.1
      · exact (hπ u).2.2 i ((input_iff T i).mpr hi)
      exact (congrFun (hπ u).1 i).symm
    rw [inactive ha]
    exact ⟨1,fun _ _ _ => rfl⟩
  refine ⟨1,?_⟩
  rintro u (_|i|i) hi
  · exact (ho hi).elim
  · rfl
  rfl

theorem sat_example (v : List Bool) (h : dropDelimited v = []) :
    true :: false :: v ∈ sat.language := by
  have hd : cnfDecoder.decode (true :: false :: v) =
      [(0,false) :: (Decoder.list literalDecoder).decode (undelimit v)] := by
    change (frames _).map (Decoder.list literalDecoder).decode = _
    rw [frames_of_ne_nil (by simp)]
    change (Decoder.list literalDecoder).decode (false :: undelimit v) ::
      (frames (dropDelimited v)).map _ = _
    rw [h,frames_nil,List.map_nil,second_clause]
  rw [sat_language]
  change cnfDecoder.decode (true :: false :: v) ∈ SAT
  rw [hd]
  exact ⟨fun _ => false,by simp⟩

theorem sat_active (k : ℕ) (hk : 2 ≤ k) : active sat (width k) := by
  rw [active_at sat_length]
  exact ⟨true :: false :: List.replicate (k-2) true,by simp;omega,sat_example _ (padding_closed _)⟩

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem frob_criterion (B : Description) (T : Finset (Coordinates n n)) :
    SimultaneousFrob h s (label (rows sat n)) (label (rows (compare B) n)) T ↔
      ¬(none ∈ T ∧ active B n ∧ covers n (inputs T)) :=
  (balanced_iff_frob h s _ _ _).symm.trans (joint_criterion B T)

theorem hidden (B : Description) {T : Finset (Coordinates n n)}
    (hs : (inputs T).card < count n) :
    SimultaneousFrob h s (label (rows sat n)) (label (rows (compare B) n)) T :=
  (frob_criterion h s B T).mpr (fun he => hs.not_ge (width_lower he.2.2))

theorem sharp (m : ℕ) (hm : 2 ≤ m) :
    (∀ T : Finset (Coordinates (width m) (width m)), (inputs T).card < m →
      SimultaneousFrob h s (label (rows sat (width m)))
        (label (rows (compare sat) (width m))) T) ∧
    ∃ S : Finset (Fin (width m)), S.card = m ∧
      ¬ SimultaneousFrob h s (readout (rows sat (width m)))
        (readout (rows (compare sat) (width m))) (insertNone S) := by
  refine ⟨fun T ht => hidden h s sat (by rw [count_width];exact ht),?_⟩
  obtain ⟨S,hs,hc⟩ := exact_cover m
  refine ⟨S,hs,?_⟩
  rw [simultaneous_iff]
  exact detects (sat_active m hm) hc

end Anchor

end PrefixGeometry

end QGCT.Cycles
