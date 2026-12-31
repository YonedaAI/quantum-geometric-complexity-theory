module

public import QGCT.Quantum.SatWeavePatterns

/-!
# The Andreev restriction on the exact SAT language
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

abbrev literalCode := encProd encNat encBool
abbrev clauseCode := encList literalCode

lemma Patterned.triple {u v w : BitString n → ℕ} (r s t : Bool)
    (hu : Patterned (fun x => encNat (u x))) (hv : Patterned (fun x => encNat (v x)))
    (hw : Patterned (fun x => encNat (w x))) :
    Patterned (fun x => clauseCode [(u x,r),(v x,s),(w x,t)]) :=
  Patterned.cons (hu.signed _) (Patterned.cons (hv.signed _)
    (Patterned.cons (hw.signed _) (Patterned.constant _)))

namespace Schema

variable (S : Schema)

lemma patterns_step (j : S.Block) (t : S.Slot) (r s : Bool) :
    Patterned (fun x : BitString (S.length m) =>
      clauseCode (Clause.relabel S.code (S.step (S.source x) j t r s))) :=
  Patterned.triple (u:=fun _ => S.code (S.acc j t.castSucc))
    (v:=fun x => dynamic false (S.source x j t))
    (w:=fun _ => S.code (S.acc j t.succ)) (!r) (!s) (r ^^ s)
    (Patterned.constant _) (Patterned.packed _ (S.source_projection j t)) (Patterned.constant _)

lemma patterns_demand (u : S.Left) (v : S.Right) :
    Patterned (fun x : BitString (S.length m) =>
      clauseCode (Clause.relabel S.code (S.demand (S.data x) u v))) :=
  Patterned.triple (u:=fun _ => S.code (S.left u)) (v:=fun _ => S.code (S.right v))
    (w:=fun x => dynamic true (S.data x u v)) false false true
    (Patterned.constant _) (Patterned.constant _) (Patterned.packed _ (S.data_projection u v))

lemma patterns_steps :
    Patterned (fun x : BitString (S.length m) => encCNF (CNF.relabel S.code (S.steps (S.source x)))) := by
  simp only [CNF.relabel,steps,List.map_map]
  exact Patterned.mapped (enc:=clauseCode) _ _ (fun z =>
    S.patterns_step z.1 z.2.1 z.2.2.1 z.2.2.2)

lemma patterns_demands :
    Patterned (fun x : BitString (S.length m) => encCNF (CNF.relabel S.code (S.demands (S.data x)))) := by
  simp only [CNF.relabel,demands,List.map_map]
  exact Patterned.mapped (enc:=clauseCode) _ _ (fun z => S.patterns_demand z.1 z.2)

theorem patterns :
    Patterned (fun x : BitString (S.length m) => encCNF (S.formula x)) := by
  simp only [formula,clauses,CNF.relabel,List.map_append,encCNF,encList_append]
  exact ((Patterned.constant _).append (S.patterns_steps (m:=m))).append (S.patterns_demands (m:=m))

theorem project (h : m ≤ S.p*S.c)
    (hL : (encCNF (S.formula (fun _ : Fin (S.length m) => false))).length + 740 ≤ L) :
    ∃ e : BitString (S.length m) → BitString L, Projection e ∧
      ∀ x, Prefix.sat.language.slice L (e x) = andreev S.b m x := by
  obtain ⟨w,hw⟩ := S.patterns (m:=m)
  dsimp only at hw
  rw [← hw,fill,List.length_map] at hL
  obtain ⟨D,hd,ht⟩ := filler (show 740 ≤ L-w.length by omega)
  have hz : (w ++ plain (encCNF D)).length = L := by
    rw [List.length_append,plain,List.length_map,hd]
    omega
  refine ⟨_,projection _ hz,fun x => ?_⟩
  rw [Bool.eq_iff_iff,Language.slice_eq_true_iff,instance_list,fill_append,
    fill_plain,hw,padding_iff ht,S.language_iff h]

end Schema

end QGCT.Quantum.SatWeave
