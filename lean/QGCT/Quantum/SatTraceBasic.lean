module

public import QGCT.Quantum.UniversalComplexity
public import QGCT.Prefix.Complete
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin

/-!
# A subcube of the binary SAT language for every Boolean program
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

/-- A sign for each primary or computed wire. -/
abbrev Signs (n k : ℕ) := Wire n k → Bool

def trace (p : Program signature n k) (x : BitString n) : Signs n k :=
  p.trace interpretation x

@[simp] lemma trace_input (p : Program signature n k) (x : BitString n) (i : Fin n) :
    trace p x (.input i) = x i := rfl

lemma trace_injective (p : Program signature n k) : Function.Injective (trace p) := by
  intro x y h
  exact funext fun i => congrFun h (.input i)

def pins (s : Signs n k) : CNF ℕ :=
  univ.toList.map fun w => [(w.toNat,s w)]

/-- Unit clauses prescribe every wire, followed by one fixed Tseitin formula. -/
def formula (p : Program signature n k) (s : Signs n k) : CNF ℕ :=
  pins s ++ tseitinCNF n p.code

lemma eval_pins (s : Signs n k) (σ : ℕ → Bool) :
    (pins s).eval σ = true ↔ ∀ w, σ w.toNat = s w := by
  simp [pins,CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]

lemma code_wf (p : Program signature n k) : Program.IsCodeFrom signature n 0 p.code :=
  (Program.isSome_ofCode_iff (n := n) (gates := p.code) (σ := signature)).mp
    (by simp)

lemma eval_tseitin (p : Program signature n k) (σ : ℕ → Bool) :
    (tseitinCNF n p.code).eval σ = true ↔
    ∀ w, σ w.toNat = trace p (fun i => σ i) w := by
  rw [eval_tseitinCNF_eq_true_iff_evalCode (code_wf p),p.evalCode_code,p.length_code]
  constructor
  · intro h w
    rw [h _ w.toNat_lt,Wire.getD_append_toNat]
    rfl
  · intro h j hj
    have hh := h (Wire.ofNat j hj)
    rw [← Wire.toNat_ofNat j hj,Wire.getD_append_toNat]
    exact hh

/-- The satisfying sign vectors are exactly the complete traces. -/
lemma formula_iff (p : Program signature n k) (s : Signs n k) :
    formula p s ∈ SAT ↔ ∃ x, trace p x = s := by
  rw [mem_SAT,CNF.Satisfiable]
  simp only [formula,CNF.eval_append,Bool.and_eq_true,eval_pins,eval_tseitin]
  constructor
  · rintro ⟨σ,hw,hσ⟩
    exact ⟨fun i => σ i,funext fun w => (hσ w).symm.trans (hw w)⟩
  · rintro ⟨x,rfl⟩
    let σ := Function.extend Wire.toNat (trace p x) (fun _ => false)
    have he (w : Wire n k) : σ w.toNat = trace p x w :=
      Function.Injective.extend_apply Wire.toNat_injective ..
    refine ⟨σ,he,?_⟩
    have hx : (fun i : Fin n => σ i) = x := funext fun i => he (.input i)
    rw [hx]
    exact he

/-- This is the fixed decoder language of the project. -/
lemma sat_iff (p : Program signature n k) (s : Signs n k) :
    encCNF (formula p s) ∈ Prefix.sat.language ↔ ∃ x, trace p x = s := by
  rw [Prefix.sat_language,← formula_iff]
  change cnfDecoder.decode (encCNF (formula p s)) ∈ SAT ↔ _
  rw [cnfDecoder.decode_enc]

end QGCT.Quantum.SatTrace
