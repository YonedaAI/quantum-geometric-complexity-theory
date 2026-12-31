module

public import QGCT.Cycles.SatDegreeWitness
public import QGCT.Cycles.SatSwitch

/-!
# An actual SAT family with independently variable literal positions

The 41-bit alternatives move the first occurrence of variable two by
one literal each. Variable zero is forced true and variable one false.
The penultimate clause contradicts the first precisely at zero controls.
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

def block : Bool → CNF ℕ
  | false => [[(0,true),(0,true),(0,true),(0,true)]]
  | true => [[(0,true)],[(1,false)],[(0,true)]]

def start : CNF ℕ := [[(0,true)],[(1,false)]]

def run (z : List Bool) : CNF ℕ := z.flatMap block

def signs (b : Bool) (z : List Bool) : Clause ℕ := (0,b) :: z.map (fun t => (0,t))

def formula (y z : List Bool) : CNF ℕ :=
  start ++ run z ++ [[(2,false)],signs false z,signs true y]

def pack (y z : List Bool) := encCNF (formula y z)

def decode (x : List Bool) : CNF ℕ := (cnfDecoder.decode x).reverse

def unpack (l : CNF ℕ) : List Bool := ((l.headD []).drop 1).map Prod.snd

def data (x : List Bool) := unpack (decode x)

def control (x : List Bool) := unpack ((decode x).drop 1)

theorem data_pack (y z : List Bool) : data (pack y z) = y := by
  simp [data,unpack,decode,pack,cnfDecoder.decode_enc,formula,signs,Function.comp_def]

theorem control_pack (y z : List Bool) : control (pack y z) = z := by
  simp [control,unpack,decode,pack,cnfDecoder.decode_enc,formula,signs,Function.comp_def]

theorem pack_injective (y z a b : List Bool) :
    pack y z = pack a b ↔ y = a ∧ z = b := by
  constructor
  · intro h
    exact ⟨by simpa only [data_pack] using congrArg data h,
      by simpa only [control_pack] using congrArg control h⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem block_length (b : Bool) : (encCNF (block b)).length = 41 := by
  cases b <;> rfl

theorem run_length (z : List Bool) : (encCNF (run z)).length = 41*z.length := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [show run (b::z) = block b ++ run z from List.flatMap_cons,concat,List.length_append,
      block_length,ih,List.length_cons]
    omega

theorem signs_length (b : Bool) (z : List Bool) :
    (encCNF [signs b z]).length = 11+10*z.length := by
  simp [encCNF,signs,Function.comp_def]
  omega

theorem pack_length (y z : List Bool) :
    (pack y z).length = 79+51*z.length+10*y.length := by
  have he : formula y z = start ++ run z ++ atom 2 false ++
      [signs false z] ++ [signs true y] := by simp [formula,atom]
  rw [pack,he,concat,concat,concat,concat]
  simp only [List.length_append,run_length,signs_length,
    show (encCNF start).length = 30 by rfl,show (encCNF (atom 2 false)).length = 27 by rfl]
  omega

theorem block_time : ComputableInPolyTime block encBool encCNF := .of_finite _

theorem formula_time :
    ComputableInPolyTime (fun p : List Bool × List Bool => formula p.1 p.2)
      (encProd encBits encBits) encCNF := by
  have h := block_time
  unfold encCNF at h
  unfold formula signs run encCNF
  fun_prop

theorem pack_time :
    ComputableInPolyTime (fun p : List Bool × List Bool => pack p.1 p.2)
      (encProd encBits encBits) encBits :=
  (ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits)
    (encIn := encCNF) (fun _ => rfl)).comp formula_time

theorem decode_time : ComputableInPolyTime decode encBits encCNF := by
  have h := cnfDecoder.computableInPolyTime
  unfold encCNF at h
  unfold decode encCNF
  fun_prop

theorem unpack_time : ComputableInPolyTime unpack encCNF encBits := by
  apply ComputableInPolyTime.listToBits.comp (g := unpack)
  unfold unpack encCNF
  fun_prop

theorem data_time : ComputableInPolyTime data encBits encBits :=
  unpack_time.comp decode_time

theorem control_time : ComputableInPolyTime control encBits encBits := by
  refine ComputableInPolyTime.comp (g := fun x => (decode x).drop 1) unpack_time ?_
  have h := decode_time
  unfold encCNF at h
  unfold encCNF
  fun_prop

end Anchor

end PrefixGeometry

end QGCT.Cycles
