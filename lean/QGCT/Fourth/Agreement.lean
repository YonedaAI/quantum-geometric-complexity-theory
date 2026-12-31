module

public import QGCT.Fourth.Table
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# The fourth finite cutoff has a witness below two to the 397
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First

theorem starts_false (w : List Bool) : false :: w ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil] at h
  exact Bool.false_ne_true h

theorem three (b c : Bool) : [true,b,c] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  cases b <;> cases c <;>
    simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
      List.map_cons,frames_nil,List.map_nil] <;> rfl

theorem four (b c : Bool) : [true,b,true,c] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  cases b <;> cases c <;>
    simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
      List.map_cons,frames_nil,List.map_nil] <;> rfl

theorem ends_empty (b c : Bool) : [true,b,false,c] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  cases b <;> cases c <;>
    simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
      List.map_cons,frames_nil,List.map_nil] at h <;>
    simp [Logic.PL.CNF.eval,Logic.PL.Clause.eval] at h

theorem by_five (w : List Bool) (hw : w.length ≤ 4) :
    ((stepOut table (w.map eBit))^[5] (init table,[])).1.state = none := by
  match w with
  | [] | false::_ | [true] => rfl
  | [true,b] => cases b <;> rfl
  | [true,b,c] => cases b <;> cases c <;> rfl
  | [true,b,c,d] => cases b <;> cases c <;> cases d <;> rfl
  | _::_::_::_::_::_ => simp at hw; omega

theorem check (w : List Bool) (hw : w.length ≤ 4) :
    Accepts table (w.map eBit) 5 ↔ w ∈ sat.language := by
  match w with
  | [] => exact iff_of_true rfl nil_yes
  | false::t => exact iff_of_false (by intro h; cases h) (starts_false _)
  | [true] => exact iff_of_false (by intro h; cases h) (one_no _)
  | [true,b] => exact iff_of_true (by cases b <;> rfl) (pair_yes b)
  | [true,b,c] => exact iff_of_true (by cases b <;> cases c <;> rfl) (three b c)
  | [true,b,true,c] => exact iff_of_true (by cases b <;> cases c <;> rfl) (four b c)
  | [true,b,false,c] =>
    exact iff_of_false (by cases b <;> cases c <;> intro h <;> cases h) (ends_empty b c)
  | _::_::_::_::_::_ => simp at hw; omega

theorem correct (w : List Bool) (hw : w.length ≤ 4) (t : ℕ) (ht : 5 ≤ t) :
    Accepts table (w.map eBit) t ↔ w ∈ sat.language := by
  obtain ⟨r,rfl⟩ : ∃ r, t = r+5 := ⟨t-5,by omega⟩
  rw [← check w hw,Accepts,simulate,Function.iterate_add_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none (by_five w hw) _) r]
  rfl

set_option exponentiation.threshold 500 in
theorem through_four : cutoff sat 4 < 2^397 := by
  let a := Ladner.index packed
  have h := Ladner.index_add_two_le packed
  rw [size] at h
  suffices Fits sat (a+1) 4 from ((cutoff_le _ _ _).mpr this).trans_lt h
  refine ⟨⟨a,Nat.lt_succ_self _⟩,?_⟩
  intro w hw
  change pIndexed (a,w) = true ↔ _
  rw [matching_bit,decoded]
  refine correct w hw _ ?_
  have ha : 3 ≤ a := by
    have hi := Ladner.length_word_lt a
    unfold a at hi
    rw [Ladner.word_index,size] at hi
    omega
  exact le_trans (show 5 ≤ (2*w.length+2)^3 from
    le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_right (by omega) ha)
end QGCT.Fourth
