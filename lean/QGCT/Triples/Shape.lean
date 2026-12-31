module

public import QGCT.Triples.Width

/-!
# The suffix stays exactly ternary with distinct variables
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

variable {φ : Formula}

theorem lamp_eq {i j : ℕ} {a b : Bool} (h : lamp i a = lamp j b) : i = j := by
  cases a <;> cases b <;> simp [lamp] at h <;> omega

theorem in_range {C : Clause ℕ} (hc : C ∈ φ) {a : Term} (ha : a ∈ C) :
    a.1 < 2^(size φ) := by
  rw [← Nat.size_le,← Nat.size_eq_bits_len]
  exact name_bound hc ha

theorem in_vars {i : ℕ} (hi : i ∈ φ.vars) : i < 2^(size φ) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨C,hc,ha⟩ := List.mem_flatten.mp ha
  exact in_range hc ha

theorem reg_tail (h : φ.IsExactThreeDistinct) : Regular (size φ+5) 3 (tail φ) := by
  intro C hc
  simp only [tail,CNF.relabel,body,List.map_append,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨_,⟨D,hd,rfl⟩,rfl⟩|⟨_,⟨i,hi,rfl⟩,rfl⟩
  · obtain ⟨a,b,c,rfl⟩ := three (h D hd).1
    have hn := (h _ hd).2
    simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,and_true] at hn
    refine ⟨rfl,?_,?_⟩
    · simp only [Clause.relabel,light,List.map_cons,List.map_nil,Prod.map_apply,
        List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
        and_true,not_false_eq_true,(addr_inj _).eq_iff]
      exact ⟨⟨fun e => hn.1.1 (lamp_eq e),fun e => hn.1.2 (lamp_eq e)⟩,
        fun e => hn.2 (lamp_eq e)⟩
    intro l hl
    obtain ⟨_,ht,rfl⟩ := List.mem_map.mp hl
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
    exact addr_lamp t.2 (in_range hd ht')
  refine ⟨rfl,?_,?_⟩
  · simp [Clause.relabel,lock,(addr_inj _).eq_iff,lamp]
  intro l hl
  simp only [lock,Clause.relabel,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false] at hl
  rcases hl with rfl|rfl|rfl
  · exact addr_low _ (by decide)
  · exact addr_lamp true (in_vars hi)
  exact addr_lamp false (in_vars hi)

theorem regular (h : φ.IsExactThreeDistinct) (j : ℕ) (a b : Bool) :
    Width.Pair (size φ + 5) (word φ j a b) :=
  ⟨_,_,reg_start _ j a b,reg_tail h,by rw [word,split]⟩
end QGCT.Triples
