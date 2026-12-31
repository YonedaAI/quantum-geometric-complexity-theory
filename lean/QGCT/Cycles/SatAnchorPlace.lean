module

public import QGCT.Cycles.SatAnchorView

/-!
# Explicit raw coordinates for the controls, payload and carried witness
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

variable {k : ℕ}

def controlSite (i : Fin k) : Fin (width k) :=
  ⟨74+41*k+10*i.val,by unfold width;omega⟩

def dataSite (i : Fin k) : Fin (width k) :=
  ⟨85+51*k+10*i.val,by unfold width;omega⟩

def witnessSite (i : Fin k) : Fin (width k) :=
  ⟨4*k+5+i.val,by unfold width;omega⟩

theorem controlSite_injective : Function.Injective (@controlSite k) := by
  intro i j h
  have he := congrArg Fin.val h
  unfold controlSite at he
  apply Fin.ext
  simp only at he
  omega

theorem dataSite_injective : Function.Injective (@dataSite k) := by
  intro i j h
  have he := congrArg Fin.val h
  unfold dataSite at he
  apply Fin.ext
  simp only at he
  omega

theorem witnessSite_injective : Function.Injective (@witnessSite k) := by
  intro i j h
  have he := congrArg Fin.val h
  unfold witnessSite at he
  apply Fin.ext
  simp only at he
  omega

theorem apart (i j : Fin k) : controlSite i ≠ dataSite j := by
  intro h
  have he := congrArg Fin.val h
  simp only [controlSite,dataSite] at he
  omega

theorem glyph_sign (b : Bool) : (glyph b)[7]? = some b := by cases b <;> rfl

theorem glyph_at (z : List Bool) {i : ℕ} (hi : i < z.length) :
    (z.flatMap glyph)[10*i+7]? = z[i]? := by
  induction z generalizing i with
  | nil => simp at hi
  | cons b z ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [glyph_length];omega)]
      exact glyph_sign _
    | succ i =>
      rw [List.getElem?_append_right (show (glyph b).length ≤ 10*(i+1)+7 by
          rw [glyph_length];omega),glyph_length,show 10*(i+1)+7-10=10*i+7 by omega,
        ih (Nat.lt_of_succ_lt_succ hi)]
      rfl

theorem read_sign (b : Bool) (z : List Bool) {i : ℕ} (hi : i < z.length) :
    (encCNF [signs b z])[17+10*i]? = z[i]? := by
  rw [signs_word,List.append_assoc,List.getElem?_append_right
    (show (glyph b).length ≤ 17 + 10*i by rw [glyph_length];omega),glyph_length,
    show 17+10*i-10=10*i+7 by omega,
    List.getElem?_append_left (by rw [glyphs_length];omega),glyph_at _ hi]

theorem layout (y z : List Bool) :
    pack y z = (encCNF start ++ encCNF (run z) ++ encCNF (atom 2 false)) ++
      encCNF [signs false z] ++ encCNF [signs true y] := by
  rw [← concat,← concat,← concat,← concat,pack]
  simp [formula,atom]

theorem layout_length (z : List Bool) :
    (encCNF start ++ encCNF (run z) ++ encCNF (atom 2 false)).length = 57+41*z.length := by
  rw [List.length_append,List.length_append,run_length,show (encCNF start).length=30 by rfl,
    show (encCNF (atom 2 false)).length=27 by rfl]
  omega

theorem packed_control (y z : List Bool) (hz : z.length = k) (i : Fin k) :
    (pack y z)[(controlSite i).val]? = z[i.val]? := by
  rw [layout,List.append_assoc,List.getElem?_append_right (by
    rw [layout_length,hz];simp only [controlSite];omega),layout_length,hz,
    show (controlSite i).val-(57+41*k)=17+10*i.val by simp only [controlSite]; omega,
    List.getElem?_append_left (by rw [signs_length,hz];omega),
    read_sign _ _ (by omega)]

theorem packed_data (y z : List Bool) (hy : y.length = k) (hz : z.length = k) (i : Fin k) :
    (pack y z)[(dataSite i).val]? = y[i.val]? := by
  rw [layout,List.getElem?_append_right (by
      rw [List.length_append,layout_length,signs_length,hz]; simp only [dataSite]; omega),
    List.length_append,layout_length,signs_length,hz,
    show (dataSite i).val-(57+41*k+(11+10*k))=17+10*i.val by simp only [dataSite]; omega,
    read_sign _ _ (by omega)]

theorem carried_at (v : List Bool) (hv : v.length = k) (i : Fin k) :
    (carry k v)[(witnessSite i).val]? = v[i.val]? := by
  rw [carry,List.getElem?_append_right (by rw [stripe_length];simp only [witnessSite];omega),
    stripe_length,show (witnessSite i).val-(4*k+5)=i.val by simp only [witnessSite]; omega,
    List.getElem?_append_left (by omega)]

end Anchor

end PrefixGeometry

end QGCT.Cycles
