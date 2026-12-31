module

public import QGCT.Relay.Lengths

/-!
# Polynomial-time construction with unary address and charged binary indices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

open ComputableInPolyTime

theorem field_time : ComputableInPolyTime
    (fun p : (Word × ℕ) × ℕ => field p.1.1.length p.1.2 p.2)
    (encProd (encProd encBits encUnary) encUnary) encBits := by
  have hw : ComputableInPolyTime
      (fun p : (Word × ℕ) × ℕ => BitString.lowBits p.1.1.length p.2 ++ [true])
      (encProd (encProd encBits encUnary) encUnary) encBits :=
    bitsAppend (bitsLow (by fun_prop) (unary_to_binary.comp (snd _ _))) (const [true])
  have hb : ComputableInPolyTime
      (fun p : (Word × ℕ) × ℕ => [p.1.2.testBit p.2])
      (encProd (encProd encBits encUnary) encUnary) encBits := by
    have hu : ComputableInPolyTime (fun p : (Word × ℕ) × ℕ => p.1.2.testBit p.2)
        (encProd (encProd encBits encUnary) encUnary) encBool :=
      binary_testBit (unary_to_binary.comp (by fun_prop)) (snd _ _)
    exact hu.of_enc_eq (fun _ => rfl)
  exact ComputableInPolyTime.delimit.comp (ComputableInPolyTime.delimit.comp
    (bitsAppend (ComputableInPolyTime.delimit.comp hw) hb))

theorem tag_time : ComputableInPolyTime
    (fun p : Word × ℕ => tag p.1 p.2) (encProd encBits encUnary) encBits := by
  simp only [tag,fields]
  apply bitsAppend _ (fst _ _)
  exact flatMapToBitsWithInput (ComputableInPolyTime.range.comp (by fun_prop)) field_time

def blank (m : ℕ) := List.replicate m false

theorem blank_time : ComputableInPolyTime
    (fun x : Word => tag (blank x.length) 0) encBits encBits := by
  have hz : ComputableInPolyTime (fun _ : Word => (0 : ℕ)) encBits encUnary := const 0
  exact tag_time.comp (ComputableInPolyTime.pair
    ((bitsReplicate false).comp (by fun_prop)) hz)
end QGCT.Relay
