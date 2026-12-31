module

public import QGCT.Cycles.SatAnchorGate

/-!
# The changed language adds exactly a prescribed relation on rejected formulas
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

def blank (y : List Bool) := pack y (List.replicate y.length false)

theorem blank_injective : Function.Injective blank := by
  intro y y' h
  exact ((pack_injective ..).mp h).1

theorem blank_length (y : List Bool) : (blank y).length = width y.length :=
  shape _ _ List.length_replicate

theorem blank_no (y : List Bool) : blank y ∉ sat.language := by
  simp [blank,pack_iff]

theorem blank_time : ComputableInPolyTime blank encBits encBits :=
  pack_time.comp ((ComputableInPolyTime.id' (encIn := encBits)).prod
    ((ComputableInPolyTime.bitsReplicate false).comp ComputableInPolyTime.length_bits))

theorem unchanged (B : Description) (x w : List Bool) (h : w.getLast? ≠ some true) :
    (compare B).check (x,w) = sat.check (x,w) := by
  have hn : event B x w ≠ true := by
    rw [ne_eq,event_iff]
    rintro ⟨y,z,v,_,_,_,rfl,_⟩
    exact h (carry_last _ _)
  rw [compare_check,Bool.eq_false_iff.mpr hn,Bool.xor_false]

theorem fallback (x : List Bool) (hx : x ∈ sat.language) :
    ∃ w : List Bool, w.length = x.length ∧ w.getLast? ≠ some true ∧
      sat.check (x,w) = true := by
  rw [sat_language] at hx
  obtain ⟨τ,hτ⟩ := hx
  let φ := cnfDecoder.decode x
  let k := x.length - φ.vars.length
  let w := φ.vars.map τ ++ List.replicate k false
  have hφ : 2 * φ.vars.length ≤ x.length := decoded x
  refine ⟨w,?_,?_,?_⟩
  · simp only [w,k,List.length_map,List.length_append,List.length_replicate]
    omega
  · by_cases hz : k = 0
    · have hn : φ.vars.length = 0 := by unfold k at hz; omega
      simp [w,hz,List.length_eq_zero_iff.mp hn]
    simp [w,List.getLast?_append,List.getLast?_replicate,hz]
  rw [sat_check,SAT.verifier]
  exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ τ _ hv).trans hτ

theorem original (B : Description) {x : List Bool} (hx : x ∈ sat.language) :
    x ∈ (compare B).language := by
  obtain ⟨w,hw,hh,he⟩ := fallback x hx
  rw [Description.accepts,compare_length,Polynomial.eval_X]
  exact ⟨w,hw,(unchanged _ _ _ hh).trans he⟩

theorem no_control {z : List Bool} (hn : true ∉ z) : z = List.replicate z.length false := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [List.mem_cons, not_or] at hn
    rw [List.length_cons,List.replicate_succ,← ih hn.2]
    cases b
    · rfl
    exact (hn.1 rfl).elim

theorem added (hB : B.length = Polynomial.X) {x : List Bool} (hx : x ∈ (compare B).language)
    (hn : x ∉ sat.language) : ∃ y, x = blank y ∧ y ∈ B.language := by
  rw [Description.accepts,compare_length,Polynomial.eval_X] at hx
  obtain ⟨w,hw,he⟩ := hx
  have hf : sat.check (x,w) ≠ true := by
    intro h
    rw [Description.accepts,sat_length,Polynomial.eval_X] at hn
    exact hn ⟨w,hw,h⟩
  rw [compare_check,Bool.eq_false_iff.mpr hf,Bool.false_xor,event_iff] at he
  obtain ⟨y,z,v,rfl,hz,hv,_,hb⟩ := he
  rw [pack_iff] at hn
  refine ⟨y,?_,?_⟩
  · rw [blank,← hz,← no_control hn]
  rw [Description.accepts,hB,Polynomial.eval_X]
  exact ⟨v,hv,hb⟩

theorem blank_accepts (hB : B.length = Polynomial.X) {y : List Bool} (hy : y ∈ B.language) :
    blank y ∈ (compare B).language := by
  rw [Description.accepts,hB,Polynomial.eval_X] at hy
  obtain ⟨v,hv,he⟩ := hy
  let w := carry y.length v
  have hw : w.length = (blank y).length := (carry_length _ v hv).trans (blank_length y).symm
  have hf : sat.check (blank y,w) ≠ true := by
    intro h
    apply blank_no y
    rw [Description.accepts,sat_length,Polynomial.eval_X]
    exact ⟨w,hw,h⟩
  rw [Description.accepts,compare_length,Polynomial.eval_X]
  refine ⟨w,hw,?_⟩
  rw [compare_check,Bool.eq_false_iff.mpr hf,Bool.false_xor,event_iff]
  exact ⟨y,List.replicate y.length false,v,rfl,List.length_replicate,hv,rfl,he⟩

theorem compare_mem (hB : B.length = Polynomial.X) (x : List Bool) :
    x ∈ (compare B).language ↔ x ∈ sat.language ∨ ∃ y, x = blank y ∧ y ∈ B.language := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr (added hB h)
  rintro (h|⟨y,rfl,h⟩)
  · exact original _ h
  exact blank_accepts hB h

theorem blank_iff (hB : B.length = Polynomial.X) (y : List Bool) :
    blank y ∈ (compare B).language ↔ y ∈ B.language := by
  rw [compare_mem hB,or_iff_right (blank_no y)]
  simp [blank_injective.eq_iff]

theorem padded_blank (x y : List Bool) : padding ++ x ≠ blank y := by
  intro h
  have he := congrArg cnfDecoder.decode h
  rw [pad_decode,blank,pack,cnfDecoder.decode_enc] at he
  exact (show tautology ≠ [(0,true)] by decide) (congrArg (fun l => l.headD []) he)

theorem compare_complete (hB : B.length = Polynomial.X) :
    NPComplete encBits (compare B).language := by
  apply Degree.padded_complete
  intro x
  rw [compare_mem hB,padded_mem]
  simp [padded_blank]

end Anchor

end PrefixGeometry

end QGCT.Cycles
