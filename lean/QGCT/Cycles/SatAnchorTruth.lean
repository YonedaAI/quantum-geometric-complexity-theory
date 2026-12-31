module

public import QGCT.Cycles.SatAnchor

/-!
# Truth and the controlled first occurrence on the SAT family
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

theorem signs_eval (τ : ℕ → Bool) (b : Bool) (z : List Bool) :
    (Clause.eval τ (signs b z) = true) ↔ τ 0 = b ∨ τ 0 ∈ z := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,ht⟩
    rcases List.mem_cons.mp hl with rfl|hm
    · exact Or.inl ht
    obtain ⟨t,htm,rfl⟩ := List.mem_map.mp hm
    exact Or.inr ((show τ 0 = t from ht).symm ▸ htm)
  rintro (h|h)
  · exact ⟨(0,b),List.mem_cons_self ..,h⟩
  exact ⟨(0,τ 0),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩),rfl⟩

theorem run_eval (τ : ℕ → Bool) (ht : τ 0 = true) (hf : τ 1 = false) (z : List Bool) :
    (run z).eval τ = true := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [show run (b::z) = block b ++ run z from List.flatMap_cons,CNF.eval_append,ih,
      Bool.and_true]
    cases b <;> simp [block,ht,hf]

theorem start_eval (τ : ℕ → Bool) :
    start.eval τ = true ↔ τ 0 = true ∧ τ 1 = false := by simp [start]

theorem formula_truth (y z : List Bool) (τ : ℕ → Bool) :
    (formula y z).eval τ = true ↔
      τ 0 = true ∧ τ 1 = false ∧ τ 2 = false ∧ true ∈ z := by
  rw [formula,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,start_eval]
  simp only [CNF.eval_cons,Bool.and_eq_true,signs_eval,CNF.eval_nil]
  constructor
  · rintro ⟨⟨⟨ht,hf⟩,_⟩,h2,hz,_⟩
    exact ⟨ht,hf,by simpa using h2,by simpa [ht] using hz⟩
  rintro ⟨ht,hf,h2,hz⟩
  exact ⟨⟨⟨ht,hf⟩,run_eval _ ht hf _⟩,by simpa using h2,by simp [ht,hz],Or.inl ht,trivial⟩

theorem pack_iff (y z : List Bool) : pack y z ∈ sat.language ↔ true ∈ z := by
  rw [sat_language]
  change cnfDecoder.decode (pack y z) ∈ SAT ↔ _
  rw [pack,cnfDecoder.decode_enc,mem_SAT]
  constructor
  · rintro ⟨τ,h⟩
    exact ((formula_truth _ _ _).mp h).2.2.2
  intro h
  exact ⟨fun a => decide (a = 0),(formula_truth ..).mpr ⟨rfl,rfl,rfl,h⟩⟩

theorem vars_append (a b : CNF ℕ) : (a ++ b).vars = a.vars ++ b.vars := by
  simp [CNF.vars]

theorem run_vars (z : List Bool) :
    2 ∉ (run z).vars ∧ (run z).vars.length + z.count true = 4*z.length := by
  induction z with
  | nil => exact ⟨by decide,rfl⟩
  | cons b z ih =>
    rw [show run (b::z) = block b ++ run z from List.flatMap_cons,vars_append,
      List.mem_append,List.length_append,List.count_cons,List.length_cons]
    have hb : 2 ∉ (block b).vars := by cases b <;> decide
    refine ⟨fun h => ih.1 (h.resolve_left hb),?_⟩
    cases b <;> simp [block,CNF.vars] at * <;> omega

theorem pos_zero (y z : List Bool) : (formula y z).vars.idxOf 0 = 0 := rfl

theorem pos_one (y z : List Bool) : (formula y z).vars.idxOf 1 = 1 := rfl

theorem pos_two (y z : List Bool) :
    (formula y z).vars.idxOf 2 + z.count true = 2+4*z.length := by
  rw [formula,vars_append,vars_append,List.append_assoc,List.idxOf_append_of_notMem
    (by decide : 2 ∉ start.vars),List.idxOf_append_of_notMem (run_vars z).1]
  have ht : (CNF.vars [[(2,false)],signs false z,signs true y]).idxOf 2 = 0 := rfl
  rw [ht,show start.vars.length = 2 by rfl]
  have := (run_vars z).2
  omega

end Anchor

end PrefixGeometry

end QGCT.Cycles
