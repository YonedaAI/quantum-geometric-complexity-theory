module

public import QGCT.Cycles.SatOrientationPromise

/-!
# A recognizable canonical promise carrying any NP restriction

The polynomial maps are embeddings of instances. In particular the only
branching test on the decoded source formula is the explicit empty clause.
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

open QGCT.Catalog.Split (Singletons concat)
open Anchor (signs signs_length data)
variable {f : List Bool → List Bool}

def contradictionFormula : CNF ℕ := [[(0,false)],[(0,true)]]

def clean (x : List Bool) : CNF ℕ :=
  if emptyClause x then contradictionFormula else cnfDecoder.decode x

theorem clean_time : ComputableInPolyTime clean encBits encCNF :=
  emptyClause_time.ite' (.const _) cnfDecoder.computableInPolyTime

theorem clean_nonempty (x : List Bool) : [] ∉ clean x := by
  unfold clean
  split
  · simp [contradictionFormula]
  next h => exact mt (emptyClause_iff x).mpr h

theorem clean_mem (x : List Bool) : clean x ∈ SAT ↔ x ∈ sat.language := by
  unfold clean
  split
  · next h =>
      have hn := negative_no (x := x) (by simp [negative,h])
      have ht : contradictionFormula ∉ SAT := by
        rw [mem_SAT]
        rintro ⟨τ,ht⟩
        simp [contradictionFormula] at ht
      exact iff_of_false ht hn
  rw [sat_language]
  rfl

def footer (b : ℕ) (y : List Bool) : Clause ℕ :=
  signs true (List.replicate (b+1) false ++ y)

theorem footer_false (b : ℕ) (y : List Bool) : (0,false) ∈ footer b y := by
  simp [footer,signs,List.replicate_succ]

theorem footer_eval (b : ℕ) (y : List Bool) (τ : ℕ → Bool) :
    (footer b y).eval τ = true := by
  rw [footer,Anchor.signs_eval]
  cases τ 0 <;> simp [List.replicate_succ]

def carryFormula (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :=
  clean (f y) ++ [footer b y]

def carrier (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :=
  encCNF (carryFormula b f y)

abbrev PolyMap (f : List Bool → List Bool) := ComputableInPolyTime f encBits encBits

theorem formula_time (b : ℕ) (hf : PolyMap f) :
    ComputableInPolyTime (carryFormula b f) encBits encCNF := by
  have h := clean_time.comp hf
  unfold carryFormula footer signs encCNF
  fun_prop

theorem carrier_time (b : ℕ) (hf : PolyMap f) : PolyMap (carrier b f) :=
  (ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits)
    (encIn := encCNF) (fun _ => rfl)).comp (formula_time b hf)

theorem carrier_mem (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    carrier b f y ∈ sat.language ↔ f y ∈ sat.language := by
  rw [← clean_mem (f y),sat_language]
  change cnfDecoder.decode (carrier b f y) ∈ SAT ↔ _
  rw [carrier,cnfDecoder.decode_enc,carryFormula,mem_SAT,mem_SAT]
  change (∃ τ, (clean (f y) ++ [footer b y]).eval τ = true) ↔
    ∃ τ, (clean (f y)).eval τ = true
  simp only [CNF.eval_append,CNF.eval_cons,footer_eval,CNF.eval_nil,Bool.and_true]

theorem carrier_no_empty (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    emptyClause (carrier b f y) = false := by
  rw [Bool.eq_false_iff,ne_eq,emptyClause_iff,carrier,cnfDecoder.decode_enc]
  simp [carryFormula,clean_nonempty,footer,signs]

theorem carrier_not_single (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    ¬ Singletons (cnfDecoder.decode (carrier b f y)) := by
  rw [carrier,cnfDecoder.decode_enc]
  intro hs
  have he : (0,true) = (0,false) :=
    hs (footer b y) (by simp [carryFormula]) _ (List.mem_cons_self ..) _ (footer_false b y)
  exact Bool.false_ne_true (congrArg Prod.snd he.symm)

theorem carrier_long (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    b < (carrier b f y).length := by
  rw [carrier,carryFormula,concat,List.length_append,footer,signs_length,
    List.length_append,List.length_replicate]
  omega

theorem read_carrier (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    readStamp b (carrier b f y) = y := by
  simp [readStamp,carrier,data,Anchor.unpack,Anchor.decode,cnfDecoder.decode_enc,
    carryFormula,footer,signs,Function.comp_def]

def carries (b : ℕ) (f : List Bool → List Bool) (x : List Bool) :=
  x == carrier b f (readStamp b x)

theorem carries_time (b : ℕ) (hf : PolyMap f) : Legal (carries b f) :=
  ComputableInPolyTime.id'.beq ((carrier_time b hf).comp (readStamp_time b))

theorem carries_iff (b : ℕ) (f : List Bool → List Bool) (x : List Bool) :
    carries b f x = true ↔ x ∈ Set.range (carrier b f) := by
  rw [carries,beq_iff_eq]
  refine ⟨fun h => ⟨_,h.symm⟩,?_⟩
  rintro ⟨y,rfl⟩
  rw [read_carrier]

theorem carries_carrier (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    carries b f (carrier b f y) = true :=
  (carries_iff ..).mpr (Set.mem_range_self _)

end Orientation

end PrefixGeometry

end QGCT.Cycles
