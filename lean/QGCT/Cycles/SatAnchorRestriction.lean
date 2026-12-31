module

public import QGCT.Cycles.SatAnchorPull
public import QGCT.Catalog.SATHierarchy

/-!
# Fixed polynomial extensions and restrictions to the negative family

An extension need only agree on the uniformly generated words blank y.
Its behavior at all other raw inputs can be arbitrary.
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

def Extends (D : Description) (L : Set (List Bool)) :=
  ∀ y, blank y ∈ L ↔ blank y ∈ D.language

theorem preimage_eq {L : Set (List Bool)} (hB : B.length = Polynomial.X)
    (h : Extends (compare B) L) : blank ⁻¹' L = B.language :=
  Set.ext fun y => (h y).trans (blank_iff hB y)

theorem extension_iff (hB : B.length = Polynomial.X) :
    (∃ L ∈ P encBits, Extends (compare B) L) ↔ B.language ∈ P encBits := by
  constructor
  · rintro ⟨L,hL,he⟩
    have hr : PolyTimeReducible encBits encBits B.language L :=
      ⟨blank,blank_time,fun y => ((he y).trans (blank_iff hB y)).symm⟩
    exact hr.mem_P hL
  intro hb
  let L : Set (List Bool) := data ⁻¹' (B.language : Set (List Bool))
  have hr : PolyTimeReducible encBits encBits L B.language :=
    ⟨data,data_time,fun _ => Iff.rfl⟩
  refine ⟨L,hr.mem_P hb,fun y => ?_⟩
  change data (blank y) ∈ B.language ↔ _
  rw [blank_iff hB,blank,data_pack]

theorem sat_extension :
    YonedaAI.UniformGoal ↔ ¬ ∃ L ∈ P encBits, Extends (compare sat) L := by
  rw [extension_iff sat_length,uniform_sat]

theorem arbitrary_on_negative (L : Set (List Bool)) (h : L ∈ NP encBits) :
    ∃ f : List Bool → List Bool, ComputableInPolyTime f encBits encBits ∧
      ∀ x, f x ∉ sat.language ∧ (f x ∈ (compare sat).language ↔ x ∈ L) := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  obtain ⟨g,hg,he⟩ := hc.2.reduce h
  exact ⟨blank ∘ g,blank_time.comp hg,fun x =>
    ⟨blank_no _,(blank_iff sat_length _).trans (he _).symm⟩⟩

theorem fixed_plain {L : Set (List Bool)} (hL : L ∈ P encBits) :
    ∃ B : Description, B.length = Polynomial.X ∧ B.language = L := by
  obtain ⟨f,hf,he⟩ := hL
  let B : Description := ⟨Polynomial.X,fun p => f p.1,
    hf.comp (ComputableInPolyTime.fst encBits encBits)⟩
  refine ⟨B,rfl,Set.ext fun x => Iff.trans (B.accepts x) ?_⟩
  change (∃ w : List Bool, w.length = Polynomial.X.eval x.length ∧ f x = true) ↔ _
  rw [he,Polynomial.eval_X]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨List.replicate x.length false,List.length_replicate,h⟩⟩

theorem degree_obstruction (d : ℕ) :
    ∃ B : Description, B.length = Polynomial.X ∧ B.language ∈ P encBits ∧
      (∃ L ∈ P encBits, Extends (compare B) L) ∧
      ∀ L ∈ DTIME encBits (· ^ d), ¬ Extends (compare B) L := by
  obtain ⟨e,he,ht⟩ := QGCT.Catalog.Split.Tag.uniform_reduction blank_time d
  obtain ⟨L,hL,hn⟩ := Set.exists_of_ssubset (DTIME_pow_ssubset_DTIME_pow he
    (Nat.lt_succ_self e))
  have hp : L ∈ P encBits := mem_P_iff_exists_mem_DTIME.mpr ⟨_,hL⟩
  obtain ⟨B,hB,hb⟩ := fixed_plain hp
  have hbp : B.language ∈ P encBits := by rw [hb]; exact hp
  refine ⟨B,hB,hbp,(extension_iff hB).mpr hbp,?_⟩
  intro E hE h
  have ht' := ht E hE
  rw [preimage_eq hB h,hb] at ht'
  exact hn ht'

theorem divergence (K : Type*) [Field K] :
    Filter.Tendsto (fun i => (grid (pull (compare sat)) i i K).rank)
      Filter.atTop Filter.atTop ↔
      ¬ ∃ L ∈ P encBits, Extends (compare sat) L := by
  simp only [copy_grid sat_length]
  exact (sat_rank K).symm.trans sat_extension

theorem reference_bounded :
    ∃ b, ∀ (K : Type) [Field K] (c m : ℕ), (grid (pull sat) c m K).rank ≤ b := by
  have hp : (pull sat).language ∈ P encBits := by rw [empty_pull]; exact empty_mem_P
  obtain ⟨b,hb⟩ := (cutoff_bounded _).mpr hp
  refine ⟨b+1,fun K _ c m => ?_⟩
  rw [grid_rank,← Finset.card_range (b+1)]
  apply card_le_card
  intro a ha
  obtain ⟨j,_,rfl⟩ := ((mem_seen _ _ _).mp ha).1
  exact mem_range.mpr (Nat.lt_succ_of_le (hb (Set.mem_range_self j)))

end Anchor

end PrefixGeometry

end QGCT.Cycles
