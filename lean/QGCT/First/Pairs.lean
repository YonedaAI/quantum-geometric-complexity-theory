module

public import QGCT.First.Codes
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# A finite upper bound at the first nontrivial input length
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

def advanceBits : List Bool := delimit [false,true,false,true,false] ++
  [true,true,false,false,true,false,true,false,false,false,false]
def stopBits : List Bool := delimit [true,false] ++ [false,false,true,false]

def advance : Key × Act := (⟨0,some 1,[]⟩, ⟨.pos,[],some 1,some 1⟩)
def stop : Key × Act := (⟨1,none,[]⟩, ⟨0,[],some 0,none⟩)

def two : Desc := ⟨0,0,[yesBlank,advance,stop]⟩
def twoBits := tag (false :: false ::
  (delimit answer ++ (delimit advanceBits ++ tag stopBits)))

theorem advance_row : row advanceBits = advance := by
  simp only [row,advanceBits,Decoder.pair,undelimit_delimit_append,
    dropDelimited_delimit_append,keyDecoder,actDecoder,Decoder.map,Decoder.list,
    undelimit,dropDelimited,frames_nil,List.map_nil]
  rfl

theorem stop_row : row stopBits = stop := by
  simp only [row,stopBits,Decoder.pair,undelimit_delimit_append,
    dropDelimited_delimit_append,keyDecoder,actDecoder,Decoder.map,Decoder.list,
    undelimit,dropDelimited,frames_nil,List.map_nil]
  rfl

theorem two_len : twoBits.length = 160 := by rfl

theorem two_decoded : descAt (Ladner.index twoBits) = two := by
  rw [descAt,Ladner.word_index,twoBits,unpack,decode,frame,frame,last_frame _ (by decide)]
  simp only [List.map_cons,List.map_nil,answer_row,advance_row,stop_row,two]

theorem two_right (w : List Bool) (hw : w.length ≤ 2) (t : ℕ) (ht : 2 ≤ t) :
    Accepts two (w.map eBit) t ↔ w ∈ sat.language := by
  obtain ⟨b,rfl⟩ : ∃ b, t = b + 2 := ⟨t-2,by omega⟩
  have h : (stepOut two (w.map eBit) (stepOut two (w.map eBit) (init two,[]))).1.state
      = none := by
    match w with
    | [] | false::_ | [true] | true::false::_ | true::true::_ => rfl
  rw [Accepts,simulate,Function.iterate_succ_apply,Function.iterate_succ_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none h _) b]
  match w with
  | [] => exact iff_of_true rfl nil_yes
  | [false] | [true] => exact iff_of_false (by intro he; cases he) (one_no _)
  | [false,u] => exact iff_of_false (by intro he; cases he) (pair_no u)
  | [true,true] | [true,false] => exact iff_of_true rfl (pair_yes _)
  | _::_::_::_ => simp at hw

theorem matching_bit (a : ℕ) (w : List Bool) :
    pIndexed (a,w) = true ↔ Accepts (descAt a) (w.map eBit) (Ladner.clock a w.length) := by
  rw [pIndexed,decide_eq_true_eq]
  rfl

theorem through_zero : cutoff sat 0 < 2^33 := by
  let a := Ladner.index tinyBits
  have h := Ladner.index_add_two_le tinyBits
  rw [tiny_len] at h
  suffices Fits sat (a+1) 0 from ((cutoff_le _ _ _).mpr this).trans_lt h
  refine ⟨⟨a,Nat.lt_succ_self _⟩,?_⟩
  intro w hw
  obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
  refine iff_of_true ?_ nil_yes
  change pIndexed (a,[]) = true
  rw [matching_bit,tiny_decoded,tiny_right _ _ (Ladner.one_le_clock _ _)]
  rfl

theorem through_two : cutoff sat 2 < 2^161 := by
  let a := Ladner.index twoBits
  have h := Ladner.index_add_two_le twoBits
  rw [two_len] at h
  suffices Fits sat (a+1) 2 from ((cutoff_le _ _ _).mpr this).trans_lt h
  refine ⟨⟨a,Nat.lt_succ_self _⟩,?_⟩
  intro w hw
  change pIndexed (a,w) = true ↔ _
  rw [matching_bit,two_decoded]
  refine two_right w hw _ ?_
  have ha : 1 ≤ a := by
    have hi := Ladner.length_word_lt a
    unfold a at hi
    rw [Ladner.word_index,two_len] at hi
    exact Nat.le_of_lt_succ (by omega)
  exact le_trans (by simp : 2 ≤ (2*w.length+2)^1)
    (Nat.pow_le_pow_right (by omega) ha)
end QGCT.First
