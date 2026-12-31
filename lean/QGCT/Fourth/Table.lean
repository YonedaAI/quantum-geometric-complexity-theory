module

public import QGCT.First.Minor
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# A short table agreeing with the decoder on words of length at most four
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

def short (q : ℕ) (a : Option ℕ) : List Bool :=
  match a with
  | none => tag (List.replicate q false)
  | some b => delimit (List.replicate q false) ++ tag (List.replicate (b+1) false)

def push : List Bool := [true,true,false,false,false,false]
def emit : List Bool := [true,true,false,false,true,false,true,false,false,false,false,false]
def halt : List Bool := [false,false,true,false,true,false]

def A := delimit (short 1 none) ++ halt
def B := delimit (short 1 (some 1)) ++ push
def C := delimit (short 0 (some 0)) ++ emit
def D := delimit (short 0 (some 1)) ++ emit
def E := delimit (short 2 (some 0)) ++ push

def skip : Act := ⟨.pos,[],none,some 0⟩
def write : Act := ⟨.pos,[],some 1,some 2⟩
def endOne : Act := ⟨0,[],some 1,none⟩

def table : Desc := ⟨0,1,[
  (⟨1,none,[]⟩,endOne),
  (⟨1,some 1,[]⟩,skip),
  (⟨0,some 0,[]⟩,write),
  (⟨0,some 1,[]⟩,write),
  (⟨2,some 0,[]⟩,skip)]⟩

def packed := tag (false :: (delimit [false] ++
  (delimit A ++ (delimit B ++ (delimit C ++ (delimit D ++ tag E))))))

set_option maxRecDepth 4096 in
theorem size : packed.length = 396 := by rfl

theorem decode_one (w : List Bool) :
    decodeDesc (false :: (delimit [false] ++ w)) = ⟨0,1,(frames w).map row⟩ := by rfl

theorem rows :
    [row A,row B,row C,row D,row E] = table.table := by
  simp only [row,A,B,C,D,E,Decoder.pair,undelimit_delimit_append,
    dropDelimited_delimit_append,keyDecoder,actDecoder,Decoder.map,Decoder.list,
    short,List.replicate,unpack,discard,emit,halt,push,undelimit,dropDelimited,
    frames_nil,List.map_nil]
  rfl

theorem decoded : descAt (Ladner.index packed) = table := by
  rw [descAt,Ladner.word_index,packed,unpack,decode_one,frame,frame,frame,frame,
    last_frame _ (by decide)]
  simp only [List.map_cons,List.map_nil,rows]
  rfl
end QGCT.Fourth
