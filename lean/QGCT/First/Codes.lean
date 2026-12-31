module

public import QGCT.First.Words

/-!
# Short descriptions in the pinned enumeration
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

def tag (w : List Bool) := w.flatMap (fun b => [true,b])

theorem unpack (w : List Bool) : undelimit (tag w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

theorem discard (w : List Bool) : dropDelimited (tag w) = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem last_frame (w : List Bool) (h : w ≠ []) : frames (tag w) = [w] := by
  have hn : tag w ≠ [] := by
    cases w with
    | nil => contradiction
    | cons => exact List.cons_ne_nil _ _
  rw [frames_of_ne_nil hn,unpack,discard,frames_nil]

theorem frame (w t : List Bool) : frames (delimit w ++ t) = w :: frames t := by
  rw [frames_of_ne_nil (by simp),undelimit_delimit_append,dropDelimited_delimit_append]

def row (w : List Bool) := (Decoder.pair keyDecoder actDecoder).decode w

theorem decode (w : List Bool) :
    decodeDesc (false :: false :: w) = ⟨0,0,(frames w).map row⟩ := by rfl

def answer : List Bool := [false,false,false,true,false,true,false]
def yesBlank : Key × Act := (⟨0,none,[]⟩, ⟨0,[],some 1,none⟩)
def tiny : Desc := ⟨0,0,[yesBlank]⟩
def tinyBits := tag (false :: false :: tag answer)

theorem answer_row : row answer = yesBlank := by
  simp only [row,answer,Decoder.pair,keyDecoder,actDecoder,Decoder.map,Decoder.list,
    undelimit,dropDelimited,frames_nil,List.map_nil]
  rfl

theorem tiny_len : tinyBits.length = 32 := by rfl

theorem tiny_decoded : descAt (Ladner.index tinyBits) = tiny := by
  rw [descAt,Ladner.word_index,tinyBits,unpack,decode,last_frame _ (by decide),
     List.map_cons,answer_row]
  rfl

theorem after_halt (d : Desc) (x : List ℕ) {c : SCfg} {out : List ℕ} (t : ℕ)
    (h : c.state = none) :
    (stepOut d x)^[t] (c,out) = (c,out) :=
  Function.iterate_fixed (stepOut_of_state_eq_none h out) t

theorem tiny_right (w : List ℕ) (t : ℕ) (ht : 0 < t) :
    Accepts tiny w t ↔ w = [] := by
  cases t with
  | zero => omega
  | succ t =>
    have hh : (stepOut tiny w (init tiny,[])).1.state = none := by
      cases w <;> rfl
    rw [Accepts,simulate,Function.iterate_succ_apply,Function.iterate_fixed
      (stepOut_of_state_eq_none hh _) t]
    cases w with
    | nil => exact iff_of_true rfl rfl
    | cons b w => exact iff_of_false (by intro h; cases h) (List.cons_ne_nil _ _)
end QGCT.First
