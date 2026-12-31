module

public import QGCT.Swap.Measure

/-!
# The response to one transposition cancels a common suffix term
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open QGCT.Triples.Front (startBits bits_length cells_unit digits)

theorem location (v : BitString d) :
    ∃ s : Word, ∀ i, i ≤ 4 → word v i = startBits i ++ s := by
  have hu (i : ℕ) (hi : i ≤ 4) :
      Consistency.Width.unitWord (liftName (width d) i,false) =
        startBits i ++ First.tag (delimit (delimit
          (List.replicate (width d+1) false ++ [true]) ++ [false])) := by
    rw [Consistency.Width.unitWord,token,Encoding.encProd_apply,digits _ hi]
    exact cells_unit _ _
  have ha (t : Word) : ∃ s : Word, ∀ i ≤ 4,
      Consistency.Width.unitWord (liftName (width d) i,false) ++ t = startBits i ++ s := by
    exact ⟨First.tag (delimit (delimit (List.replicate (width d+1) false ++ [true]) ++
      [false])) ++ t, fun i hi => by rw [hu i hi,List.append_assoc]⟩
  simp only [word,split,header,control,prefixForm,concat,Triples.Front.head,CNF.relabel,
    List.map_append,List.map_cons,List.map_nil,Clause.relabel,Prod.map_apply,id_eq,
    clause_cons,Consistency.Width.cons_delimit,List.append_assoc]
  exact ha _

theorem group (v : BitString d) :
    ∃ s : Word, word v 1 = startBits 1 ++ s ∧ word v 2 = startBits 2 ++ s ∧
      word v 4 = startBits 4 ++ s := by
  obtain ⟨s,h⟩ := location v
  exact ⟨s,(h 1) (by decide),(h 2) (by decide),
    (h 4) (by decide)⟩

def response (f : Word → Bool) (x : Word) :=
  f (startBits 2 ++ x.drop 24) ^^ f (startBits 1 ++ x.drop 24)

theorem reading (f : Word → Bool) (v : BitString d) :
    response f (word v 1) = (f (word v 2) ^^ f (word v 1)) := by
  obtain ⟨s,h₁,h₂,_⟩ := group v
  rw [response,h₁,h₂,List.drop_left' (bits_length 1)]

theorem cancel (f g : Word → Bool) :
    response (fun x => f x ^^ g (x.drop 24)) = response f := by
  funext x
  simp only [response,List.drop_left' (bits_length _)]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _
end QGCT.Swap
