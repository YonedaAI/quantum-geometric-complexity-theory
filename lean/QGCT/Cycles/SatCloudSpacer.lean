module

public import QGCT.Cycles.SatCloudStatistic

/-!
# Tautological aligned padding of every length from twenty-four

Padding does not need fresh names, so the same witness statistic can
control every input length and every injection of the pinned names.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

def oddSpacer (j : ℕ) := delimit (false :: (delimit [false,true] ++ List.replicate j true))

theorem odd_length (j : ℕ) : (oddSpacer j).length = 13+2*j := by
  simp [oddSpacer,length_delimit]
  omega

theorem odd_eval (j : ℕ) (x : Word) (τ : ℕ → Bool) :
    CNF.eval τ (formula (oddSpacer j ++ x)) = CNF.eval τ (formula x) := by
  let y := false :: (delimit [false,true] ++ List.replicate j true)
  have hc : ∃ C : Clause ℕ, clause y = (0,false)::(0,true)::C := by
    rw [clause,show y = _ from rfl,frame_head,dropDelimited_false_cons,frames_delimit_append,
      List.map_cons,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨C,hC⟩ := hc
  have he : formula (oddSpacer j ++ x) = clause y :: formula x := by
    rw [parse,oddSpacer,frames_delimit_append,List.map_cons,parse]
  rw [he,hC]
  cases ht : τ 0 <;> simp [Clause.eval,Literal.eval,ht]

def spacer (j : ℕ) :=
  if j%2 = 1 then oddSpacer ((j-13)/2) else reset ++ oddSpacer ((j-24)/2)

theorem spacer_length (hj : 24 ≤ k) : (spacer k).length = k := by
  unfold spacer
  split
  · rw [odd_length]
    omega
  rw [List.length_append,reset_length,odd_length]
  omega

theorem spacer_eval (j : ℕ) (x : Word) (τ : ℕ → Bool) :
    CNF.eval τ (formula (spacer j ++ x)) = CNF.eval τ (formula x) := by
  unfold spacer
  split
  · apply odd_eval
  rw [List.append_assoc,show formula (reset ++ (oddSpacer ((j-24)/2) ++ x)) =
      formula reset ++ formula (oddSpacer ((j-24)/2) ++ x) from reset_decode [] _,
    CNF.eval_append,reset_good,Bool.true_and,odd_eval]

def insert (n : ℕ) (V : Fin r → ℕ) (z : BitString r) (s : ℕ) :=
  let u := encCNF (Suffix.units V z)
  u ++ spacer (n - (u.length+s))

theorem insert_length (V : Fin r → ℕ) (z : BitString r) (s : ℕ)
    (hn : (encCNF (Suffix.units V z)).length + s + 24 ≤ n) :
    (insert n V z s).length + s = n := by
  unfold insert
  rw [List.length_append,spacer_length (by omega)]
  omega

theorem insert_truth (n : ℕ) (V : Fin r → ℕ) (z : BitString r) (x : Word) :
    (insert n V z x.length ++ x ∈ sat.language ↔ encCNF (Suffix.units V z) ++ x ∈ sat.language) := by
  unfold insert
  rw [List.append_assoc,semantics,semantics,read_prefix,read_prefix]
  simp only [CNF.eval_append,spacer_eval]

theorem Law.inserted {c : Bool} {z : BitString r} (h : Law f n c (first r) z)
    {V : Fin r → ℕ} (hV : Function.Injective V) (x : Word)
    (hn : (encCNF (Suffix.units V z)).length + x.length + 24 ≤ n) :
    (f (insert n V z x.length ++ x) ≠ c ↔
      ∃ τ, (∀ i, τ (V i) = z i) ∧ CNF.eval τ (formula x) = true) := by
  have hh := insert_length V z _ hn
  have hr : (insert n V z x.length ++ x).length = n := by rw [List.length_append,hh]
  rw [← h _ hr (by unfold insert;rw [List.append_assoc];exact fun _ hw => force_first hV hw),
    insert_truth,semantics,read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,Suffix.units,eval_series,eval_atom]

def rangeNames (b r : ℕ) : Fin r → ℕ := fun i => 2^b+i.val

theorem range_inj (b r : ℕ) : Function.Injective (rangeNames b r) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel h)

theorem range_length (z : BitString r) (hr : r ≤ 2^b) :
    (encCNF (units (rangeNames b r) z)).length = r*(8*b+19) := pins_length z hr

theorem labelled_range (hr : r ≤ 2^b) (hn : r*(8*b+19)+24 ≤ n) :
    Separated (fun z : BitString r => insert n (rangeNames b r) z 0 ++ []) n := by
  refine ⟨fun z => ?_,fun z => ?_,?_⟩
  · rw [List.length_append,List.length_nil]
    exact insert_length _ _ _ (by rw [range_length z hr];omega)
  · rw [show 0 = ([] : Word).length from rfl,insert_truth,fresh_units (range_inj _ _)]
    · exact (semantics _).mpr ⟨fun _ => false,by rw [parse,frames_nil];rfl⟩
    intro i
    simp [parse,frames_nil,CNF.vars]
  intro z u w hz hu
  unfold insert at hz hu
  rw [List.append_assoc] at hz hu
  exact (force_first (range_inj _ _) hz).symm.trans (force_first (range_inj _ _) hu)

theorem Cap.unified {M : ℕ} (h : Cap f n M)
    (hr : r ≤ 2^b) (hn : r*(8*b+19)+24 ≤ n) (hs : 2*M < 2^r) :
    Unified f n (f (blank n)) := by
  let Y := fun z : BitString r => insert n (rangeNames b r) z 0 ++ []
  let c := f (blank n)
  have hh : Separated Y n := labelled_range hr hn
  have hd : NegativeColor f n c := ⟨blank n,blank_length _,blank_no (by omega),rfl⟩
  obtain ⟨C⟩ := hh.class_cloud hd
  intro x hx hp
  by_contra he
  have he' : NegativeColor f n (!c) := ⟨x,hx,hp,Bool.eq_not_of_ne he⟩
  obtain ⟨D⟩ := hh.class_cloud he'
  have hC := h _ C
  have hD := h _ D
  have hk := class_total f Y c
  rw [show Fintype.card (BitString r) = 2^r by simp [BitString]] at hk
  omega

theorem Cap.uniform_first {M : ℕ} (h : Cap f n M)
    (hr : r+1 ≤ 2^b) (hn : (r+1)*(8*b+19)+24 ≤ n) (hs : M < 2^r) :
    Unified f n (f (blank n)) ∧
      (exceptions f n (f (blank n)) (first r)).card ≤ M := by
  have hc := h.unified hr hn (by rw [pow_succ];omega)
  exact ⟨hc,h.laws (by omega) hc _⟩

end Suffix

end CloudGeometry

end QGCT.Cycles
