module

public import QGCT.Walsh.Defects
public import QGCT.Consistency.Report

/-!
# A disjoint deletion conflict per surviving column with arbitrary shorter answers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open QGCT.Deletion (Right conflict)
open QGCT.Consistency (Fault)
open QGCT.Consistency.Panel (units checked nonthin)
variable {g : Word → Bool} {b : Bool} {E : Finset Word}
variable {v w : BitString d} {X Y Z : Word}

structure Report (g : Word → Bool) (E : Finset Word) (p q : ℕ) (b : Bool)
    (v : BitString d) (X Y Z : Word) : Prop where
  fault : Fault {u | g u = true} 3 (raw (d+1)) (4*(d+1)+2) (width d p q) (tail p q v) X Y Z
  wrong : ¬Right {u | g u = true} X
  initial : ∃ x, g X = g (test p q b x v) ∧ X.Sublist (test p q b x v)
  clear : ∀ u ∈ [X,Y,Z], u ∉ E
  localCheck : conflict X Y Z (g X) (g Y) (g Z) = true

theorem Report.word (h : Report g E p q b v X Y Z) {u} (hu : u ∈ [X,Y,Z]) :
    cylinder p q v u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact h.fault.first
  · exact h.fault.second
  exact h.fault.third

theorem Report.disjoint (h : Report g E p q b v X Y Z)
    {X' Y' Z'} (h' : Report g E p q b w X' Y' Z') (hne : v ≠ w) :
    List.Disjoint [X,Y,Z] [X',Y',Z'] :=
  fun _ hu hu' => hne ((distinct d p q).unique (h.word hu) (h'.word hu'))

def sameAt (f g : Word → Bool) (E : Finset Word) (n : ℕ) :=
  ∀ u : Word, u.length = n → u ∉ E → g u = f u

theorem report (h : v ∈ uncovered f E d p q b)
    (he : ∀ x, test p q b x v ∉ E → g (test p q b x v) = f (test p q b x v)) :
    ∃ X Y Z, Report g E p q b v X Y Z := by
  obtain ⟨⟨x,hx⟩,avoid⟩ := misses h
  have hr := belongs p q b x v
  have hw : ¬Right {u | g u = true} (test p q b x v) := by
    simpa only [Right,Set.mem_ofPred_eq,he x (avoid _ hr)] using hx
  obtain ⟨X,Y,Z,hf,hh,hi,hs⟩ := hr.propagate (units p q (extend true v)) hw
  refine ⟨X,Y,Z,hf,hh,⟨x,Bool.eq_iff_iff.mpr hi,hs⟩,?_,hf.executable g (fun _ => Iff.rfl)⟩
  intro u hu
  apply avoid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact hf.first
  · exact hf.second
  exact hf.third

theorem simultaneous (h : v ∈ uncovered f E d p q b)
    (he : sameAt f g E (width d p q)) :
    (∃ X Y Z, Report g E p q b v X Y Z) ∧
      ∃ X Y Z, Report (checked g) E p q b v X Y Z ∧
        Deletion.Split X Y Z ∧ Y ≠ Z ∧
        (checked g X ≠ (checked g Y || checked g Z)) := by
  have ha := report (g:=g) h (fun _ hx => he _ (size ..) hx)
  have hh : ∀ x, test p q b x v ∉ E →
      checked g (test p q b x v) = f (test p q b x v) := by
    intro x hx
    have hn : ¬Deletion.Thin (test p q b x v) := nonthin _ _ (Nat.succ_pos d)
    simp [checked,Deletion.thin_iff,hn,he _ (size ..) hx]
  obtain ⟨X,Y,Z,hf⟩ := report h hh
  have hthin : Deletion.Thin X → (checked g X = true ↔ Deletion.leaf X = true) :=
    fun ht => by simp [checked,Deletion.thin_iff,ht]
  obtain ⟨hs,_,_,hne,_,_,hl⟩ := hf.fault.strict hthin
  refine ⟨ha,X,Y,Z,hf,hs,hne,fun heq => hl ?_⟩
  simp only [Set.mem_ofPred_eq,heq,Bool.or_eq_true]
end QGCT.Walsh
