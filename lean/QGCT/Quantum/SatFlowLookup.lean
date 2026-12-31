module

public import QGCT.Quantum.SatFlowAddress

/-!
# A parity-of-lookups subfunction of the exact SAT language
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

abbrev Rows (b : ℕ) := 2^b
abbrev Count (b : ℕ) := Rows b * b

variable {f : BitString b → Bool} {u : BitString (Count b)}

def table (f : BitString b → Bool) : CNF ℕ :=
  univ.toList.map fun z => [(address z,f z)]

def pair (i j : ℕ) : CNF ℕ :=
  [[(i,true),(j,false)],[(i,false),(j,true)]]

def queries (u : BitString (Count b)) : CNF ℕ :=
  (univ : Finset (Fin (Rows b))).toList.flatMap fun i : Fin (Rows b) => pair i (address (row u i))

def fixed (f : BitString b → Bool) : CNF ℕ :=
  table f ++ [[((last (Rows b)).toNat,true)]] ++ tseitinCNF (Rows b) (combine (Rows b)).code

def instanceCNF (f : BitString b → Bool) (u : BitString (Count b)) : CNF ℕ :=
  queries u ++ fixed f

lemma table_eval (f : BitString b → Bool) (σ : ℕ → Bool) :
    (table f).eval σ = true ↔ ∀ z, σ (address z) = f z := by
  simp [table,CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]

lemma pair_eval (i j : ℕ) (σ : ℕ → Bool) :
    (pair i j).eval σ = true ↔ σ i = σ j := by
  simp only [pair,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  cases σ i <;> cases σ j <;> decide

lemma queries_eval (u : BitString (Count b)) (σ : ℕ → Bool) :
    (queries u).eval σ = true ↔ ∀ i : Fin (Rows b), σ i = σ (address (row u i)) := by
  simp [queries,CNF.eval_flatMap_eq_true_iff,pair_eval]

def chosen (f : BitString b → Bool) (u : BitString (Count b)) : BitString (Rows b) :=
  fun i => f (row u i)

lemma cnf_eval (f : BitString b → Bool) (u : BitString (Count b)) (σ : ℕ → Bool) :
    (instanceCNF f u).eval σ = true ↔
      (∀ i : Fin (Rows b), σ i = σ (address (row u i))) ∧
      ((∀ z, σ (address z) = f z) ∧ σ (last (Rows b)).toNat = true) ∧
      ∀ w, σ w.toNat = SatTrace.trace (combine (Rows b)) (fun i => σ i) w := by
  rw [instanceCNF,fixed,CNF.eval_append,Bool.and_eq_true,queries_eval,CNF.eval_append,
    Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true,table_eval,SatTrace.eval_tseitin]
  simp

lemma simultaneous (f : BitString b → Bool) (u : BitString (Count b)) :
    ∃ σ : ℕ → Bool, (∀ z, σ (address z) = f z) ∧
      ∀ w, σ w.toNat = SatTrace.trace (combine (Rows b)) (chosen f u) w := by
  let τ := Function.extend address f (fun _ => false)
  refine ⟨fun j => if h : j < Rows b + (4*Rows b+1)
    then SatTrace.trace (combine (Rows b)) (chosen f u) (Wire.ofNat j h)
    else τ j,?_,?_⟩
  · intro z
    have he := address_lower z
    have ht : 0 < 2^b := by positivity
    dsimp only
    rw [dite_eq_right (by unfold Rows;omega)]
    exact Function.Injective.extend_apply address_inj ..
  intro w
  dsimp only
  rw [dite_eq_left w.toNat_lt,Wire.ofNat_toNat]

/-- The fixed decoder tests parity of the selected entries of an arbitrary
Boolean table. Each of the b address bits occurs twice per lookup. -/
theorem instance_iff (f : BitString b → Bool) (u : BitString (Count b)) :
    encCNF (instanceCNF f u) ∈ Prefix.sat.language ↔ parity (Rows b) (chosen f u) = true := by
  rw [Prefix.sat_language]
  change cnfDecoder.decode (encCNF (instanceCNF f u)) ∈ SAT ↔ _
  rw [cnfDecoder.decode_enc,mem_SAT,CNF.Satisfiable]
  simp only [cnf_eval]
  constructor
  · rintro ⟨σ,hq,⟨ht,ho⟩,hs⟩
    have he : (fun i : Fin (Rows b) => σ i) = chosen f u := funext fun i => (hq i).trans (ht _)
    rw [hs,he,combine_eval] at ho
    exact ho
  intro hx
  obtain ⟨σ,ht,hs⟩ := simultaneous f u
  have he : (fun i : Fin (Rows b) => σ i) = chosen f u := funext fun i => hs (.input i)
  exact ⟨σ,fun i => (congrFun he i).trans (ht _).symm,⟨ht,by rw [hs,combine_eval,hx]⟩,by rw [he];exact hs⟩

theorem parity_iff (u : BitString (Count b)) :
    encCNF (instanceCNF (parity b) u) ∈ Prefix.sat.language ↔ parity (Count b) u = true := by
  rw [instance_iff]
  unfold chosen
  rw [row_parity]

end QGCT.Quantum.SatFlow
