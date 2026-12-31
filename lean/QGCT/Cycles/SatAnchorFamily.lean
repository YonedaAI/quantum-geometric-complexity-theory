module

public import QGCT.Cycles.SatAnchorRestriction

/-!
# Restrict the comparison to the entire family of encoded formulas

The same polynomial guard is used on both sides. The restricted SAT
language is in P. Restricting the comparison for SAT is NP-complete.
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

def member (x : List Bool) : Bool :=
  (x == pack (data x) (control x)) && ((control x).length == (data x).length)

theorem member_time : ComputableInPolyTime member encBits encBool := by
  have h := ComputableInPolyTime.length_bits
  have hk := (h.comp control_time).beq (h.comp data_time)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.id'.beq (pack_time.comp (data_time.prod control_time))).prod hk)

theorem member_iff (x : List Bool) :
    member x = true ↔ ∃ y z, x = pack y z ∧ z.length = y.length := by
  rw [member,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  constructor
  · exact fun h => ⟨_,_,h⟩
  rintro ⟨y,z,rfl,h⟩
  rw [data_pack,control_pack]
  exact ⟨rfl,h⟩

theorem member_blank (y : List Bool) : member (blank y) = true :=
  (member_iff _).mpr ⟨y,_,rfl,List.length_replicate⟩

def trim (D : Description) : Description where
  length := D.length
  check p := member p.1 && D.check p
  efficient := ComputableInPolyTime.bool_and.comp
    ((member_time.comp (ComputableInPolyTime.fst _ _)).prod D.efficient)

theorem trim_mem (D : Description) (x : List Bool) :
    x ∈ (trim D).language ↔ member x = true ∧ x ∈ D.language := by
  rw [Description.accepts,Description.accepts]
  change (∃ w : List Bool, w.length = _ ∧ (member x && D.check (x,w)) = true) ↔ _
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨w,hw,hx,h⟩ => ⟨hx,w,hw,h⟩,fun ⟨hx,w,hw,h⟩ => ⟨w,hw,hx,h⟩⟩

theorem trim_blank (hB : B.length = Polynomial.X) (y : List Bool) :
    blank y ∈ (trim (compare B)).language ↔ y ∈ B.language := by
  rw [trim_mem,and_iff_right (member_blank y),blank_iff hB]

def constantFalse (z : List Bool) : Bool := z == List.replicate z.length false

theorem constantFalse_time : ComputableInPolyTime constantFalse encBits encBool :=
  ComputableInPolyTime.id'.beq
    ((ComputableInPolyTime.bitsReplicate false).comp ComputableInPolyTime.length_bits)

theorem not_constant (z : List Bool) : (!constantFalse z) = true ↔ true ∈ z := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,constantFalse,beq_iff_eq]
  refine ⟨fun hn => by_contra (fun h => hn (no_control h)),?_⟩
  intro h he
  exact (show true ∉ List.replicate z.length false by simp) (he ▸ h)

theorem reference_formula (x : List Bool) :
    x ∈ (trim sat).language ↔ member x = true ∧ true ∈ control x := by
  rw [trim_mem]
  refine and_congr_right fun h => ?_
  obtain ⟨y,z,rfl,_⟩ := (member_iff _).mp h
  rw [control_pack,pack_iff]

theorem reference_poly : (trim sat).language ∈ P encBits := by
  have h := ComputableInPolyTime.bool_not.comp (constantFalse_time.comp control_time)
  refine ⟨_,ComputableInPolyTime.bool_and.comp (member_time.prod h),fun x => ?_⟩
  refine (reference_formula x).trans ?_
  change _ ↔ (member x && !constantFalse (control x)) = true
  rw [Bool.and_eq_true,not_constant]

theorem trim_split (hB : B.length = Polynomial.X) (x : List Bool) :
    x ∈ (trim (compare B)).language ↔
      member x = true ∧ (true ∈ control x ∨ data x ∈ B.language) := by
  rw [trim_mem]
  refine and_congr_right fun h => ?_
  obtain ⟨y,z,rfl,hz⟩ := (member_iff _).mp h
  rw [control_pack,data_pack]
  by_cases ht : true ∈ z
  · exact iff_of_true (original _ ((pack_iff ..).mpr ht)) (Or.inl ht)
  rw [or_iff_right ht,show pack y z = blank y by rw [blank,← hz,← no_control ht],blank_iff hB]

theorem trim_poly (hB : B.length = Polynomial.X) (hp : B.language ∈ P encBits) :
    (trim (compare B)).language ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := hp
  have h1 := ComputableInPolyTime.bool_not.comp (constantFalse_time.comp control_time)
  have h2 := ComputableInPolyTime.bool_or.comp (h1.prod (hf.comp data_time))
  refine ⟨_,ComputableInPolyTime.bool_and.comp (member_time.prod h2),fun x => ?_⟩
  refine (trim_split hB x).trans ?_
  change _ ↔ (member x && (!constantFalse (control x) || f (data x))) = true
  rw [Bool.and_eq_true,Bool.or_eq_true,not_constant]
  exact and_congr Iff.rfl (or_congr Iff.rfl (he _))

theorem restricted_complete : NPComplete encBits (trim (compare sat)).language := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  exact ⟨Description.in_NP _,hc.2.trans
    ⟨blank,blank_time,fun y => (trim_blank sat_length y).symm⟩⟩

theorem restricted_degree (d : ℕ) :
    ∃ B : Description, B.length = Polynomial.X ∧ (trim (compare B)).language ∈ P encBits ∧
      (trim (compare B)).language ∉ DTIME encBits (· ^ d) := by
  obtain ⟨B,hB,hp,_,hn⟩ := degree_obstruction d
  refine ⟨B,hB,trim_poly hB hp,fun h => hn _ h ?_⟩
  intro y
  exact (trim_blank hB y).trans (blank_iff hB y).symm

end Anchor

end PrefixGeometry

end QGCT.Cycles
