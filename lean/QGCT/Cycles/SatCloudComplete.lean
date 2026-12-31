module

public import QGCT.Cycles.SatCloudTerminal

/-!
# A short uniformly permissive completion for every feasible raw prefix

Finish the last pair, restore alignment inside the pending outer
clause, then append two opposite signs to that clause. Any feasible
prefix admits a satisfying extension of at most 34 bits after which
further payloads decode independently.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

open QGCT.Deletion (full)

theorem aligned_formula {A : Word} (ha : Aligned A) (x : Word) :
    formula (A ++ x) = formula A ++ formula x := by
  rw [parse,ha x,List.map_append,parse,parse]

theorem remainder (P : Word) :
    ∃ A B e : Word, Aligned A ∧ (e = [] ∨ e = [true]) ∧
      P = A ++ (QGCT.First.tag B ++ e) := by
  by_cases hh : dropDelimited P = []
  · have hp := raw P
    rw [hh,List.append_nil] at hp
    rcases edge_shape P with he|⟨_,he⟩
    · rw [he] at hp
      have ha : Aligned P := by
        have hh : P = delimit (undelimit P) := hp
        exact Eq.mpr (congrArg Aligned hh) (aligned_delimit _)
      exact ⟨P,[],[],ha,Or.inl rfl,by simp [QGCT.First.tag]⟩
    exact ⟨[],_,_,by simp [Aligned],he,hp⟩
  obtain ⟨A,B,e,ha,he,hp⟩ := remainder (dropDelimited P)
  exact ⟨delimit (undelimit P) ++ A,B,e,(aligned_delimit _).append ha,he,
    (full hh).trans (by rw [hp,List.append_assoc])⟩
termination_by P.length
decreasing_by exact length_dropDelimited_lt (by rintro rfl;exact hh rfl)

def bridge := reset ++ [false,true,false,true,true]

theorem bridge_good (B : Word) (τ : ℕ → Bool) : Clause.eval τ (clause (B ++ bridge)) = true := by
  let body : Word := [false,true,false,true,true]
  have ht := reset_good τ
  have hh : frames reset = [body] := by
    simpa only [List.append_nil,frames_nil,reset,body] using frames_delimit_append body []
  rw [parse,hh,List.map_cons,List.map_nil] at ht
  have he : Clause.eval τ (clause body) = true :=
    List.all_eq_true.mp ht _ List.mem_cons_self
  have hc : clause (B ++ bridge) = clause (B ++ reset) ++ clause body := by
    rw [bridge,← List.append_assoc,clause,reset_align B _,List.map_append]
    rfl
  rw [hc,Clause.eval,List.any_append]
  exact Bool.or_eq_true_iff.mpr (Or.inr he)

theorem bridge_raw (B : Word) :
    QGCT.First.tag B ++ delimit bridge = delimit (B ++ bridge) := by
  simp only [delimit,QGCT.First.tag,List.flatMap_append,List.append_assoc]

theorem aligned_completion (P : Word) :
    ∃ A B U : Word, Aligned A ∧ (∃ y : Word, P = A ++ y) ∧ U.length ≤ 34 ∧
      P ++ U = A ++ delimit (B ++ bridge) := by
  obtain ⟨A,B,e,ha,he,hp⟩ := remainder P
  rcases he with rfl|rfl
  · exact ⟨A,B,delimit bridge,ha,⟨_,hp⟩,by decide,by
      rw [hp,List.append_nil,List.append_assoc,bridge_raw]⟩
  refine ⟨A,B ++ [false],false :: delimit bridge,ha,⟨_,hp⟩,by decide,?_⟩
  rw [hp,List.append_assoc,List.append_assoc,← bridge_raw,QGCT.Deletion.tag_app,
    List.append_assoc]
  rfl

theorem complete {P x : Word} (hp : P ++ x ∈ sat.language) :
    ∃ U : Word, U.length ≤ 34 ∧ Aligned (P ++ U) ∧ P ++ U ∈ sat.language := by
  obtain ⟨A,B,U,ha,⟨y,hy⟩,hu,hE⟩ := aligned_completion P
  rw [hy,List.append_assoc,semantics,aligned_formula ha] at hp
  obtain ⟨τ,hτ⟩ := hp
  rw [CNF.eval_append,Bool.and_eq_true] at hτ
  refine ⟨U,hu,?_,?_⟩
  · rw [hE]
    exact ha.append (aligned_delimit _)
  rw [hE,semantics,aligned_formula ha]
  have hh : frames (delimit (B ++ bridge)) = [B ++ bridge] := by
    simpa only [List.append_nil,frames_nil] using frames_delimit_append (B ++ bridge) []
  refine ⟨τ,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true,parse (delimit _),hh,List.map_cons,List.map_nil]
  exact ⟨hτ.1,by simpa using bridge_good B τ⟩

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
