module

public import QGCT.Deletion.Sectors

/-!
# Each address admits a linear-overhead tautological prefix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

open Uniform.Search

def pair (b : ℕ) : Clause ℕ := [(b,true),(b,false)]
def block (b : ℕ) : Word := delimit (encList (encProd encNat encBool) (pair b))

theorem block_parse (b : ℕ) (x : Word) :
    formula (block b ++ x) = pair b :: formula x := by
  let L := Decoder.pair Decoder.nat Decoder.bool
  change (frames (block b ++ x)).map (Decoder.list L).decode = _
  rw [block,frames_delimit_append,List.map_cons,(Decoder.list L).decode_enc]
  rfl

theorem block_mem (b : ℕ) (x : Word) :
    block b ++ x ∈ sat.language ↔ x ∈ sat.language := by
  rw [semantics,semantics,block_parse]
  apply exists_congr
  intro τ
  cases h : τ (b) <;> simp [pair,h]

def header : Word → Word
  | [] => []
  | b::s => block (name b) ++ header s

theorem padded (s x : Word) : header s ++ x ∈ sat.language ↔ x ∈ sat.language := by
  induction s with
  | nil => exact Iff.rfl
  | cons b s ih => rw [header,List.append_assoc,block_mem,ih]

theorem marked (s x : Word) : header s ++ x ∈ sector s := by
  change Mark (s.map name) (formula (header s ++ x))
  induction s with
  | nil => exact trivial
  | cons b s ih =>
    rw [header,List.append_assoc,block_parse,List.map_cons,Mark]
    exact ⟨by simp [Named,pair],ih⟩

theorem block_length (b : Bool) : (block (name b)).length = if b then 37 else 21 := by
  cases b <;> rfl

theorem overhead (s : Word) : (header s).length ≤ 37*s.length := by
  induction s with
  | nil => simp [header]
  | cons b s ih =>
    rw [header,List.length_append,List.length_cons,block_length]
    split <;> omega

def withPrefix (s : Word) (F : Set Word) := {x : Word | header s ++ x ∈ F}

theorem prefix_time (s : Word) {F : Set Word} (h : F ∈ P encBits) :
    withPrefix s F ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := mem_P.mp h
  have hh : ComputableInPolyTime (fun x => header s ++ x) encBits encBits := by fun_prop
  exact mem_P.mpr ⟨_,hf.comp hh,fun x => he _⟩

theorem prefix_index (i : ℕ) (s : Word) :
    ∃ j, base j = withPrefix s (base i) := exhaustive (prefix_time s (base_poly i))
end QGCT.Deletion
