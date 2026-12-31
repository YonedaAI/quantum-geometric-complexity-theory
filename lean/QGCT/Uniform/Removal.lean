module

public import QGCT.Uniform.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# Removing a finite menu on a complete prefix sector

This is the constant-advice case of the Karp–Lipton argument.
We apply CSLib's existing prefix self-reduction separately at a fixed
instance. Its polynomial closure proof specializes the fold argument
in CSLib, Classes/TFNP/SearchToDecision (Samuel Schlesinger, Apache-2.0).
The menu may give an arbitrary answer outside that instance.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace QGCT.Uniform.Level

variable (D : Description)

def Correct (L : Set Word) (x : Word) := ∀ u : Word, u.length ≤ budget D x →
  (tag D (x,u) ∈ L ↔ ∃ v, rel D x (u ++ v))

private theorem closure {V F : Word × Word → Bool}
    (hV : ComputableInPolyTime V pairsEnc encBool)
    (hF : ComputableInPolyTime F pairsEnc encBool) :
    ComputableInPolyTime (prefixSearchRun V F (budget D)) encBits encBits := by
  unfold pairsEnc at hV hF
  have hs : ComputableInPolyTime
      (fun y : (Word × Word) × Bool => prefixSearchStep V F y.1.1 y.1.2)
      (encProd (encProd encBits encBits) encBool) encBits := by
    polytime [prefixSearchStep]
  unfold prefixSearchRun
  refine foldlWithInput_of_bounded_growth (const []) ⟨(bitsReplicate false).comp (budget_poly D),
    hs,inferInstance,inferInstance⟩ (growth := fun _ => 1) ⟨.const 1,fun _ _ _ _ => ?_⟩
  simp only [Turing.MultiTapeTM.encBits_apply,prefixSearchStep]
  split_ifs <;> simp

/-- A sound polynomial sublanguage containing every yes instance where L is correct. -/
theorem covered {L : Set Word} (hl : L ∈ P encBits) :
    ∃ B ∈ P encBits, B ⊆ D.language ∧
      ∀ x ∈ D.language, Correct D L x → x ∈ B := by
  obtain ⟨g,hg,he⟩ := mem_P.mp hl
  obtain ⟨_,V,hV,hrel⟩ := mem_FNP.mp
    (show rel D ∈ FNP encBits from verifierSearch_mem_FNP D.efficient)
  let F (z : Word × Word) := decide (z.2.length ≤ budget D z.1) && g (tag D z)
  have hp : ComputableInPolyTime F pairsEnc encBool := by
    have hb := budget_poly D
    have ht := hg.comp (tag_poly D)
    change ComputableInPolyTime (fun z => g (tag D z)) (encProd encBits encBits) encBool at ht
    unfold F pairsEnc
    polytime
  let run := prefixSearchRun V F (budget D)
  have hr : ComputableInPolyTime run encBits encBits := closure D hV hp
  let B := {x | rel D x (run x)}
  have hB : B ∈ P encBits := mem_P.mpr ⟨fun x => V (x,run x),hV.comp (id'.prod hr),
    fun x => hrel _ _⟩
  refine ⟨B,hB,fun x hx => (domain D x).mpr ⟨run x,hx⟩,fun x hx hc => ?_⟩
  have hfx (u : Word) : F (x,u) = true ↔ ∃ v, rel D x (u ++ v) := by
    simp only [F,Bool.and_eq_true,decide_eq_true_eq,← he]
    constructor
    · exact fun h => (hc u h.1).mp h.2
    intro h
    have hl : u.length ≤ budget D x := by
      obtain ⟨v,hv⟩ := h
      have hm := rel_length D hv
      rw [List.length_append] at hm
      omega
    exact ⟨hl,(hc u hl).mpr h⟩
  exact rel_prefixSearchRun (R := fun _ : Word => rel D x)
    (V := fun z => V (x,z.2)) (D := fun z => F (x,z.2)) (n := fun _ => budget D x)
    (fun _ w => hrel x w) (fun _ => hfx) (fun _ _ hw => (rel_length D hw).le)
    (a := x) ((domain D x).mp hx)

theorem finite_cover {S : Set (Set Word)} (hs : S.Finite) (hp : S ⊆ P encBits) :
    ∃ B ∈ P encBits, B ⊆ D.language ∧
      ∀ x ∈ D.language, ∀ L ∈ S, Correct D L x → x ∈ B := by
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅,empty_mem_P,Set.empty_subset _,fun _ _ _ h => False.elim h⟩
  | @insert L S _ _ ih =>
    obtain ⟨B,hb,hb',hf⟩ := ih (fun _ h => hp (Set.mem_insert_of_mem _ h))
    obtain ⟨A,ha,ha',hg⟩ := covered D (hp (Set.mem_insert L S))
    refine ⟨A ∪ B,union_mem_P ha hb,Set.union_subset ha' hb',?_⟩
    rintro x hx T (rfl|hT) ht
    · exact Or.inl (hg x hx ht)
    exact Or.inr (hf x hx T hT ht)

theorem removal {S : Set (Set Word)} (hs : S.Finite) (hp : S ⊆ P encBits)
    (h : ∀ x ∈ D.language, ∃ L ∈ S, Correct D L x) : D.language ∈ P encBits := by
  obtain ⟨B,hb,hb',hf⟩ := finite_cover D hs hp
  have he : D.language = B := Set.Subset.antisymm (fun x hx => by
    obtain ⟨L,hl,hc⟩ := h x hx
    exact hf x hx L hl hc) hb'
  exact he.symm ▸ hb

theorem Lift.removal {D : Description} (E : Lift D) (h : Advice E.verifier.language) :
    D.language ∈ P encBits := by
  obtain ⟨S,hs,hp,hh⟩ := h
  apply Level.removal D hs hp
  intro x _
  obtain ⟨L,hl,hL⟩ := hh (width D x)
  exact ⟨L,hl,fun u hu => (hL _ (length_tag D hu)).symm.trans (E.extension x u)⟩

end QGCT.Uniform.Level
