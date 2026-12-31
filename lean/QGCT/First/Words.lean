module

public import QGCT.Prefix.Table
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# A separating pattern in the actual binary SAT language
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

theorem frames_cons (b : Bool) (w : List Bool) :
    frames (b::w) = undelimit (b::w) :: frames (dropDelimited (b::w)) :=
  frames_of_ne_nil (List.cons_ne_nil _ _)

theorem nil_yes : [] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false, ?_⟩
  simp only [cnfDecoder, Decoder.list, frames_nil, List.map_nil]
  rfl

theorem one_no (b : Bool) : [b] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  cases b <;>
    simp only [cnfDecoder, Decoder.list, frames_cons, frames_nil, undelimit,
      dropDelimited, List.map_cons, List.map_nil] at h <;> exact Bool.false_ne_true h

theorem pair_yes (b : Bool) : [true,b] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  cases b <;>
    simp only [cnfDecoder, Decoder.list, frames_cons, frames_nil, undelimit,
      dropDelimited, List.map_cons, List.map_nil] <;> rfl

theorem pair_no (b : Bool) : [false,b] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  cases b <;>
    simp only [cnfDecoder, Decoder.list, frames_cons, frames_nil, undelimit,
      dropDelimited, List.map_cons, List.map_nil] at h <;> exact Bool.false_ne_true h

theorem four_yes (b : Bool) : [true,b,true,false] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  cases b <;>
    simp only [cnfDecoder, Decoder.list, frames_cons, frames_nil, undelimit,
      dropDelimited, List.map_cons, List.map_nil] <;> rfl

theorem four_no (b : Bool) : [true,b,false,false] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  cases b <;>
    simp only [cnfDecoder, Decoder.list, frames_cons, frames_nil, undelimit,
      dropDelimited, List.map_cons, List.map_nil] at h <;>
    simp [Logic.PL.CNF.eval, Logic.PL.Clause.eval] at h

def descAt (i : ℕ) := decodeDesc (undelimit (Ladner.word i))
def Accepts (d : Desc) (w : List ℕ) (t : ℕ) : Prop :=
  simulate d w t = ([1],true)

theorem matched {m i : ℕ} (h : Matches sat m i) {w : List Bool} (hw : w.length ≤ m) :
    Accepts (descAt i) (w.map eBit) (Ladner.clock i w.length) ↔ w ∈ sat.language := by
  refine Iff.trans ?_ (h w hw)
  change _ ↔ pIndexed (i,w) = true
  rw [pIndexed,decide_eq_true_eq]
  rfl
end QGCT.First
