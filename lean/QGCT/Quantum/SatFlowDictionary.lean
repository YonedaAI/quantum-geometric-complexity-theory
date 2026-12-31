module

public import QGCT.Quantum.SatFlowSupport

/-!
# One projection for all dictionaries and all row addresses
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM


variable {f : BitString b → Bool} {u : BitString (Count b)}

abbrev Dictionary (b : ℕ) := BitString b → Bool
abbrev Span (b : ℕ) := Count b + Rows b

def number (b : ℕ) : BitString b ≃ Fin (Rows b) :=
  Fintype.equivFinOfCardEq SatTrace.words

def hybrid (f : Dictionary b) (u : BitString (Count b)) : BitString (Span b) :=
  Fin.append u (fun i => f ((number b).symm i))

def injectQueries (b : ℕ) : Pattern (Span b) :=
  ((univ : Finset (Fin (Rows b))).toList.flatMap testPair).map
    (Sum.map id (Fin.castAdd (Rows b)))

def slot (z : BitString b) : Pattern (Span b) :=
  frame (frame (plain (delimit (encNat (address z))) ++
    [.inr (Fin.natAdd (Count b) (number b z))]))

def suffixCNF (b : ℕ) : CNF ℕ :=
  [[((last (Rows b)).toNat,true)]] ++ tseitinCNF (Rows b) (combine (Rows b)).code

def joint (b : ℕ) : Pattern (Span b) :=
  injectQueries b ++ (univ.toList.flatMap slot ++ plain (encCNF (suffixCNF b)))

lemma fill_queries (f : Dictionary b) (u : BitString (Count b)) :
    fill (hybrid f u) (injectQueries b) = encCNF (queries u) := by
  have he := fill_design f u
  rw [design,fill_append,fill_plain,instanceCNF,encCNF,encList_append] at he
  have hr : read (hybrid f u) ∘ Sum.map id (Fin.castAdd (Rows b)) = read u := by
    funext z
    cases z <;> simp [read,hybrid]
  rw [injectQueries,fill,List.map_map,hr]
  exact List.append_cancel_right he

lemma fill_slot (f : Dictionary b) (u : BitString (Count b)) (z : BitString b) :
    fill (hybrid f u) (slot z) = encCNF [[(address z,f z)]] := by
  rw [slot,fill_frame,fill_frame,fill_append,fill_plain]
  have hs : fill (hybrid f u) [.inr (Fin.natAdd (Count b) (number b z))] = [f z] := by
    simp [fill,read,hybrid]
  rw [hs]
  simp only [encCNF,encList_cons,encList_nil,List.append_nil]
  rfl

lemma fill_joint (f : Dictionary b) (u : BitString (Count b)) :
    fill (hybrid f u) (joint b) = encCNF (instanceCNF f u) := by
  have hs (l : List (BitString b)) : fill (hybrid f u) (l.flatMap slot) =
      encCNF (l.map fun z => [(address z,f z)]) := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.flatMap_cons,fill_append,fill_slot,ih]
      simp [encCNF]
  rw [joint,fill_append,fill_queries,fill_append,hs,fill_plain]
  simp only [instanceCNF,fixed,table,suffixCNF,encCNF,encList_append,List.append_assoc]

lemma joint_length (hb : 0 < b) : (joint b).length ≤ 3000*Count b := by
  have he := instance_length hb (fun _ => false) (fun _ => false)
  rw [← fill_joint,fill,List.length_map] at he
  exact he

def lookupParity (f : Dictionary b) (u : BitString (Count b)) :=
  parity (Rows b) (chosen f u)

lemma common_projection (hb : 0 < b) (hl : 3000*Count b+740 ≤ L) :
    ∃ d : BitString (Span b) → BitString L, Projection d ∧
      ∀ f u, Prefix.sat.language.slice L (d (hybrid f u)) = lookupParity f u := by
  have hw := joint_length hb
  obtain ⟨D,hd,he⟩ := filler (show 740 ≤ L-(joint b).length by omega)
  have hz : (joint b ++ plain (encCNF D)).length = L := by
    rw [List.length_append,plain,List.length_map,hd]
    omega
  refine ⟨_,projection _ hz,?_⟩
  intro f u
  rw [Bool.eq_iff_iff,Language.slice_eq_true_iff,instance_list,fill_append,fill_plain,
    fill_joint,padding_iff he,instance_iff]
  rfl

end QGCT.Quantum.SatFlow
