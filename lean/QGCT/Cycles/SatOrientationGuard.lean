module

public import QGCT.Cycles.SatOrientationGram

/-!
# Adding the singleton tests and any finite prefix to a promise

The supplemental test is uniform. It keeps whole rows of the original
verifier even on repeated literals and on rejected instances.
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

open QGCT.Catalog.Split (Singletons twin twin_poly)

def single (x : List Bool) : Bool :=
  (cnfDecoder.decode x).all fun c => c.all fun l => c.all fun r => l == r

theorem single_time : Legal single := by
  apply ComputableInPolyTime.comp (f := fun φ : CNF ℕ =>
    φ.all fun c => c.all fun l => c.all fun r => l == r) _ cnfDecoder.computableInPolyTime
  unfold encCNF
  fun_prop

theorem single_iff (x : List Bool) : single x = true ↔ Singletons (cnfDecoder.decode x) := by
  simp only [single,List.all_eq_true,beq_iff_eq,Singletons]

def cover (R : List Bool → Bool) (b : ℕ) (x : List Bool) :=
  R x || decide (x.length ≤ b) || single x

theorem cover_time (hR : Legal R) (b : ℕ) : Legal (cover R b) :=
  ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_or.comp (hR.prod
      (ComputableInPolyTime.unary_le' ComputableInPolyTime.length_bits
        (.const b)))).prod single_time)

theorem cover_iff (R : List Bool → Bool) (b : ℕ) (x : List Bool) :
    cover R b x = true ↔ R x = true ∨ x.length ≤ b ∨ Singletons (cnfDecoder.decode x) := by
  simp only [cover,Bool.or_eq_true,decide_eq_true_eq,single_iff,or_assoc]

theorem enlarged (hR : Legal R) (b : ℕ) (h : ∃ L ∈ P encBits, Extends sat R L) :
    ∃ L ∈ P encBits, Extends sat (cover R b) L := by
  obtain ⟨L,⟨f,hf,he⟩,hl⟩ := h
  obtain ⟨g,hg,hg'⟩ := twin_poly
  let E := {x : List Bool | x.length ≤ b ∧ x ∈ sat.language}
  have hs : E.Finite := (Set.finite_range (word b)).subset fun x hx => includes _ _ hx.1
  obtain ⟨t,ht,ht'⟩ := hs.mem_P (enc := encBits)
  let a (x : List Bool) := if R x then f x else if decide (x.length ≤ b) then t x else g x
  have ha : Legal a := hR.ite' hf
    ((ComputableInPolyTime.unary_le' ComputableInPolyTime.length_bits (.const b)).ite' ht hg)
  refine ⟨{x | a x = true},⟨a,ha,fun _ => Iff.rfl⟩,fun x hx => ?_⟩
  change a x = true ↔ _
  unfold a
  rw [cover_iff] at hx
  by_cases hr : R x = true
  · rw [ite_eq_left hr,← he]
    exact hl x hr
  rw [ite_eq_right hr]
  by_cases hd : x.length ≤ b
  · rw [ite_eq_left (decide_eq_true hd),← ht']
    exact and_iff_right hd
  rw [ite_eq_right (by simpa using hd),← hg']
  exact QGCT.Catalog.Split.agrees ((hx.resolve_left hr).resolve_left hd)

def preserve (hR : Legal R) (b : ℕ) := adjust sat (cover_time hR b)

theorem preserve_poly (hR : Legal R) (b : ℕ) :
    (preserve hR b).language ∈ P encBits ↔ ∃ L ∈ P encBits, Extends sat R L := by
  rw [preserve,poly_iff sat_length]
  refine ⟨?_,enlarged hR b⟩
  rintro ⟨L,hL,hl⟩
  exact ⟨L,hL,fun x hx => hl x ((cover_iff ..).mpr (Or.inl hx))⟩

theorem preserve_promise (hR : Legal R) (b : ℕ) : Fixed sat (preserve hR b) R :=
  fun _ hx => unchanged sat _ ((cover_iff ..).mpr (Or.inl hx))

theorem preserve_single (hR : Legal R) (b : ℕ) {x : List Bool}
    (hx : Singletons (cnfDecoder.decode x)) (w : List Bool) :
    (preserve hR b).check (x,w) = sat.check (x,w) :=
  unchanged sat _ ((cover_iff ..).mpr (Or.inr (Or.inr hx))) w

theorem preserve_short (hR : Legal R) (b : ℕ) {x : List Bool}
    (hx : x.length ≤ b) (w : List Bool) :
    (preserve hR b).check (x,w) = sat.check (x,w) :=
  unchanged sat _ ((cover_iff ..).mpr (Or.inr (Or.inl hx))) w

theorem preserve_pair (hR : Legal R) (b : ℕ) : PairData sat (preserve hR b) :=
  pair sat _

end Orientation

end PrefixGeometry

end QGCT.Cycles
