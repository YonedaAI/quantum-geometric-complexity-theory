module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# A 492-bit program through length five

The two explicit programs give upper bounds at lengths three and five.
Neither witness asserts minimality or a new strict increase.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 550
open scoped Classical

namespace QGCT.AfterRelease

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth

def X := delimit (short 1 none) ++ halt
def Y := delimit (short 1 (some 1)) ++ [true,true,false,false,false,false,false,false]
def U := delimit (short 2 (some 0)) ++ push
def V := delimit (short 2 (some 1)) ++ push
def R := delimit (short 0 none) ++ halt
def S := delimit (short 0 (some 1)) ++ halt
def T := delimit (short 0 (some 0)) ++ [true,true,false,false,false,false,false]

def fiveTable : Desc := ⟨0,1,[
  (⟨1,none,[]⟩,endOne),
  (⟨1,some 1,[]⟩,⟨.pos,[],none,some 2⟩),
  (⟨2,some 0,[]⟩,skip),
  (⟨2,some 1,[]⟩,skip),
  (⟨0,none,[]⟩,endOne),
  (⟨0,some 1,[]⟩,endOne),
  (⟨0,some 0,[]⟩,⟨.pos,[],none,some 1⟩)]⟩

def fivePacked := tag (false :: (delimit [false] ++
  (delimit X ++ (delimit Y ++ (delimit U ++ (delimit V ++ (delimit R ++
    (delimit S ++ tag T))))))))

theorem five_size : fivePacked.length = 492 := by rfl

theorem five_rows :
    [row X,row Y,row U,row V,row R,row S,row T] = fiveTable.table := by
  simp only [row,X,Y,U,V,R,S,T,Decoder.pair,undelimit_delimit_append,
    dropDelimited_delimit_append,keyDecoder,actDecoder,Decoder.map,Decoder.list,
    short,List.replicate,unpack,discard,halt,push,undelimit,dropDelimited,
    frames_nil,List.map_nil]
  rfl

theorem five_decoded : descAt (Ladner.index fivePacked) = fiveTable := by
  rw [descAt,Ladner.word_index,fivePacked,unpack,decode_one,frame,frame,frame,frame,
    frame,frame,last_frame _ (by decide)]
  simp only [List.map_cons,List.map_nil,five_rows]
  rfl

theorem left_yes (b c d : Bool) : [true,b,true,c,d] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  cases b <;> cases c <;> cases d <;>
    simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
      List.map_cons,frames_nil,List.map_nil] <;> rfl

theorem right_yes (b c : Bool) : [true,b,false,true,c] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  cases b <;> cases c <;>
    simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
      List.map_cons,frames_nil,List.map_nil] <;> rfl

theorem both_no (b c : Bool) : [true,b,false,false,c] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  cases b <;> cases c <;>
    simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
      List.map_cons,frames_nil,List.map_nil] at h <;>
    simp [Logic.PL.CNF.eval,Logic.PL.Clause.eval] at h

theorem two_right3 (w : List Bool) (hw : w.length ≤ 3) (t : ℕ) (ht : 2 ≤ t) :
    Accepts two (w.map eBit) t ↔ w ∈ sat.language := by
  by_cases h : w.length ≤ 2
  · exact two_right w h t ht
  obtain ⟨s,rfl⟩ : ∃ s, t = s+2 := ⟨t-2,by omega⟩
  have hi : ((stepOut two (w.map eBit))^[2] (init two,[])).1.state = none := by
    match w with
    | [] | false::_ | [true] | true::false::_ | true::true::_ => rfl
  rw [Accepts,simulate,Function.iterate_add_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none hi _) s]
  match w with
  | [] | [_] | [_,_] => simp at h
  | false::_ => exact iff_of_false (by intro he;cases he) (starts_false _)
  | [true,b,c] => exact iff_of_true (by cases b <;> rfl) (three b c)
  | _::_::_::_::_ => simp at hw; omega

theorem by_six (w : List Bool) (hw : w.length ≤ 5) :
    ((stepOut fiveTable (w.map eBit))^[6] (init fiveTable,[])).1.state = none := by
  match w with
  | [] | false::_ | [true] => rfl
  | [true,b] => cases b <;> rfl
  | [true,b,c] => cases b <;> cases c <;> rfl
  | [true,b,c,d] => cases b <;> cases c <;> cases d <;> rfl
  | [true,b,c,d,e] => cases b <;> cases c <;> cases d <;> cases e <;> rfl
  | _::_::_::_::_::_::_ => simp at hw; omega

theorem gives_no {x : List ℕ} (h : simulate fiveTable x 6 = ([],true)) : ¬ Accepts fiveTable x 6 := by
  rw [Accepts,h]
  simp

set_option maxHeartbeats 600000 in
theorem five_check (w : List Bool) (hw : w.length ≤ 5) :
    Accepts fiveTable (w.map eBit) 6 ↔ w ∈ sat.language := by
  match w with
  | [] => exact iff_of_true rfl nil_yes
  | false::t => exact iff_of_false (gives_no rfl) (starts_false _)
  | [true] => exact iff_of_false (gives_no rfl) (one_no _)
  | [true,b] => exact iff_of_true (by cases b <;> rfl) (pair_yes b)
  | [true,b,c] => exact iff_of_true (by cases b <;> cases c <;> rfl) (three b c)
  | [true,b,true,c] => exact iff_of_true (by cases b <;> cases c <;> rfl) (four b c)
  | [true,b,false,c] =>
    exact iff_of_false (gives_no (by cases b <;> cases c <;> rfl)) (ends_empty b c)
  | [true,b,true,c,d] => exact iff_of_true (by cases b <;> cases c <;> cases d <;> rfl) (left_yes b c d)
  | [true,b,false,true,c] =>
    exact iff_of_true (by cases b <;> cases c <;> rfl) (right_yes b c)
  | [true,b,false,false,c] =>
    exact iff_of_false (gives_no (by cases b <;> cases c <;> rfl)) (both_no b c)
  | _::_::_::_::_::_::_ => simp at hw; omega

theorem five_correct (w : List Bool) (hw : w.length ≤ 5) (t : ℕ) (ht : 6 ≤ t) :
    Accepts fiveTable (w.map eBit) t ↔ w ∈ sat.language := by
  obtain ⟨r,rfl⟩ : ∃ r, t = r+6 := ⟨t-6,by omega⟩
  rw [←five_check w hw,Accepts,simulate,Function.iterate_add_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none (by_six w hw) _) r]
  rfl

theorem through_five : cutoff sat 5 < 2^493 := by
  let a := Ladner.index fivePacked
  have h := Ladner.index_add_two_le fivePacked
  rw [five_size] at h
  suffices Fits sat (a+1) 5 from ((cutoff_le _ _ _).mpr this).trans_lt h
  refine ⟨⟨a,Nat.lt_succ_self _⟩,?_⟩
  intro w hw
  change pIndexed (a,w) = true ↔ _
  rw [matching_bit,five_decoded]
  refine five_correct w hw _ ?_
  have ha : 3 ≤ a := by
    have hi := Ladner.length_word_lt a
    unfold a at hi
    rw [Ladner.word_index,five_size] at hi
    omega
  exact le_trans (show 6 ≤ (2*w.length+2)^3 from
    le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_right (by omega) ha)

end QGCT.AfterRelease
