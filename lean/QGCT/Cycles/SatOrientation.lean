module

public import QGCT.Cycles.SatAnchorMatrix
public import QGCT.Catalog.SATTwin

/-!
# A fixed extension with a rowwise choice of phase

Keep a prescribed polynomially recognizable promise unchanged. Outside
it choose the verifier's sign so the all-zero witness always accepts.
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

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

abbrev Legal (R : List Bool → Bool) := ComputableInPolyTime R encBits encBool

def change (B : Description) (R : List Bool → Bool) (x : List Bool) : Bool :=
  !(R x || B.check (x,List.replicate x.length false))

theorem change_time (B : Description) (hR : Legal R) : Legal (change B R) := by
  have hf : ComputableInPolyTime (fun x : List Bool => List.replicate x.length false)
      encBits encBits := by fun_prop
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bool_or.comp
      (hR.prod (B.efficient.comp (ComputableInPolyTime.id'.prod hf))))

def adjust (B : Description) (hR : Legal R) : Description where
  length := Polynomial.X
  check p := B.check p ^^ change B R p.1
  efficient := ComputableInPolyTime.bool_xor.comp
    (B.efficient.prod ((change_time B hR).comp (ComputableInPolyTime.fst encBits encBits)))

theorem adjust_check (B : Description) (hR : Legal R) (x w : List Bool) :
    (adjust B hR).check (x,w) = (B.check (x,w) ^^ change B R x) := rfl

theorem unchanged (B : Description) (hR : Legal R) {x : List Bool} (hx : R x = true)
    (w : List Bool) : (adjust B hR).check (x,w) = B.check (x,w) := by
  simp [adjust_check,change,hx]

theorem adjusted_mem (hB : B.length = Polynomial.X) (hR : Legal R) (x : List Bool) :
    x ∈ (adjust B hR).language ↔ (R x = true → x ∈ B.language) := by
  by_cases hx : R x = true
  · rw [Description.accepts,Description.accepts,hB]
    simp only [hx,true_implies,unchanged B hR hx]
    rfl
  simp only [Bool.eq_false_iff.mpr hx,Bool.false_eq_true,false_implies,iff_true,Description.accepts]
  refine ⟨List.replicate x.length false,?_,?_⟩
  · rw [List.length_replicate,show (adjust B hR).length = Polynomial.X by rfl,Polynomial.eval_X]
  rw [adjust_check,change,Bool.eq_false_iff.mpr hx,Bool.false_or]
  cases B.check (x,List.replicate x.length false) <;> rfl

def Extends (B : Description) (R : List Bool → Bool) (L : Set (List Bool)) :=
  ∀ x, R x = true → (x ∈ L ↔ x ∈ B.language)

theorem adjusted_extends (hB : B.length = Polynomial.X) (hR : Legal R) :
    Extends B R (adjust B hR).language := by
  intro x hx
  change x ∈ (adjust B hR).language ↔ x ∈ B.language
  simpa only [hx,true_implies] using adjusted_mem hB hR x

theorem poly_iff (hB : B.length = Polynomial.X) (hR : Legal R) :
    (adjust B hR).language ∈ P encBits ↔ ∃ L ∈ P encBits, Extends B R L := by
  refine ⟨fun h => ⟨_,h,adjusted_extends hB hR⟩,?_⟩
  rintro ⟨L,⟨f,hf,he⟩,hl⟩
  refine ⟨fun x => !R x || f x,ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_not.comp hR).prod hf),fun x => ?_⟩
  change x ∈ (adjust B hR).language ↔ (!R x || f x) = true
  rw [adjusted_mem hB hR]
  by_cases hx : R x = true
  · simp [hx,← he,hl x hx]
  simp [Bool.eq_false_iff.mpr hx]

theorem pair (B : Description) (hR : Legal R) (x v w : List Bool) :
    ((adjust B hR).check (x,v) ^^ (adjust B hR).check (x,w)) =
      (B.check (x,v) ^^ B.check (x,w)) := by
  simp only [adjust_check]
  cases B.check (x,v) <;> cases B.check (x,w) <;> cases change B R x <;> rfl

def Fixed (B D : Description) (R : List Bool → Bool) :=
  ∀ x, R x = true → ∀ w, D.check (x,w) = B.check (x,w)

def PairData (B D : Description) :=
  ∀ x v w, (D.check (x,v) ^^ D.check (x,w)) = (B.check (x,v) ^^ B.check (x,w))

theorem fixed_extends (hB : B.length = Polynomial.X) (hD : D.length = Polynomial.X)
    (h : Fixed B D R) : Extends B R D.language := by
  intro x hx
  change x ∈ D.language ↔ _
  simp only [Description.accepts,hD,hB,h x hx]

theorem pair_iff (B D : Description) :
    PairData B D ↔ ∃ f : List Bool → Bool, Legal f ∧
      ∀ x w, D.check (x,w) = (B.check (x,w) ^^ f x) := by
  constructor
  · intro h
    have hv := ComputableInPolyTime.id' (encIn := encBits) |>.prod
      (ComputableInPolyTime.const (encOut := encBits) [])
    refine ⟨fun x => D.check (x,[]) ^^ B.check (x,[]),
      ComputableInPolyTime.bool_xor.comp ((D.efficient.comp hv).prod
        (B.efficient.comp hv)),fun x w => ?_⟩
    have aux : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → a = (c ^^ (b ^^ d)) := by decide
    exact aux _ _ _ _ (h x w [])
  rintro ⟨f,_,hf⟩ x v w
  rw [hf,hf]
  cases B.check (x,v) <;> cases B.check (x,w) <;> cases f x <;> rfl

theorem extension_criterion (hB : B.length = Polynomial.X) (hR : Legal R) :
    (∃ L ∈ P encBits, Extends B R L) ↔
      ∃ D : Description, D.length = Polynomial.X ∧ D.language ∈ P encBits ∧
        Fixed B D R ∧ PairData B D := by
  constructor
  · intro h
    exact ⟨adjust B hR,rfl,(poly_iff hB hR).mpr h,fun _ => unchanged B hR,pair B hR⟩
  rintro ⟨D,hD,hd,hf,_⟩
  exact ⟨_,hd,fixed_extends hB hD hf⟩

end Orientation

end PrefixGeometry

end QGCT.Cycles
