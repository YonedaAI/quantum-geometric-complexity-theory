module

public import QGCT.Triples.Frame

/-!
# Uniformity of the two control readings on the original binary encoding
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

open ComputableInPolyTime

theorem light_time : ComputableInPolyTime light (encProd encNat encBool)
    (encProd encNat encBool) := by
  have hc : ComputableInPolyTime (fun a : Term => if a.2 then (8:ℕ) else 9)
      (encProd encNat encBool) encNat := (snd _ _).ite (const _) (const _)
  exact (binary_add' (binary_mul' (const 4) (fst _ _)) hc).prod (const true)

theorem lock_time : ComputableInPolyTime lock encNat (encClause encNat) := by
  have hl (b : Bool) : ComputableInPolyTime (fun i => lamp i b) encNat encNat :=
    binary_add' (binary_mul' (const 4) id') (const _)
  exact cons' (const _) (cons' ((hl true).prod (const false))
    (cons' ((hl false).prod (const false)) (const [])))

theorem body_time : ComputableInPolyTime body encCNF encCNF :=
  (listAppend (encClause encNat)).comp
    (((ComputableInPolyTime.map (ComputableInPolyTime.map light_time))).prod
      ((ComputableInPolyTime.map lock_time).comp (CNF.computableInPolyTime_vars encNat)))

theorem size_time : ComputableInPolyTime size encCNF encUnary :=
  length_bits_comp (encoding_comp id')

theorem pins_time : ComputableInPolyTime
    (fun p : Formula × ℕ => pins (size p.1) p.2) (encProd encCNF encUnary) encCNF := by
  have hc : ComputableInPolyTime (fun p : ℕ × ℕ => [(slot p.2,p.1.testBit p.2),(0,true)])
      (encProd encUnary encUnary) (encClause encNat) :=
    cons' ((binary_add' (binary_mul' (const 4) (unary_to_binary.comp (snd _ _))) (const 3)).prod
      (binary_testBit (unary_to_binary.comp (fst _ _)) (snd _ _))) (const _)
  exact mapWith hc (snd _ _) (ComputableInPolyTime.range.comp (size_time.comp (fst _ _)))

theorem word_time (a b : Bool) : ComputableInPolyTime
    (fun p : Formula × ℕ => word p.1 p.2 a b) (encProd encCNF encUnary) encBits := by
  have hr : ComputableInPolyTime (fun p : Formula × ℕ => record p.1 p.2 a b)
      (encProd encCNF encUnary) encCNF :=
    (listAppend (encClause encNat)).comp
      (((listAppend (encClause encNat)).comp (pins_time.prod (const (frame a b)))).prod
        (body_time.comp (fst _ _)))
  have hg : ComputableInPolyTime
      (fun p : (Formula × ℕ) × ℕ => address (size p.1.1) p.2)
      (encProd (encProd encCNF encUnary) encNat) encNat :=
    binary_add' (binary_two_pow.comp (unary_add'
      (size_time.comp ((fst _ _).comp (fst _ _))) (const 4))) (snd _ _)
  have hh : ComputableInPolyTime (fun p : Formula × ℕ => expand p.1 p.2 a b)
      (encProd encCNF encUnary) encCNF := CNF.computableInPolyTime_relabelWithInput
    (α:=Formula × ℕ) (encIn:=encProd encCNF encUnary)
    (f:=fun p => address (size p.1)) (φ:=fun p => record p.1 p.2 a b)
    (encV:=encNat) (encW:=encNat) hr hg
  exact hh.encoding_comp
end QGCT.Triples
