module

public import QGCT.Swap.Truth

/-!
# Uniform widths after relabeling an ordered parity formula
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

open QGCT.Triples.Front (head)

def size (d : ℕ) := width d+5
def control (d i : ℕ) := (prefixForm d i).relabel (liftName (width d))
def fixed (v : BitString d) := (Anchors.fixedBits v).relabel (liftName (width d))
def links (d : ℕ) := (Anchors.links d).relabel (liftName (width d))
def header (v : BitString d) (i : ℕ) := control d i ++ fixed v

theorem split (v : BitString d) (i : ℕ) :
    expand v i = header v i ++ links d := by
  simp only [expand,header,record,control,fixed,links,CNF.relabel,List.map_append]

theorem raise_length {i : ℕ} (h : (encNat i).length = raw d) :
    (encNat (liftName (width d) i)).length = size d := by
  apply Triples.addr_length
  have hi : Nat.size i ≤ raw d := by rw [← Nat.size_eq_bits_len,← Encoding.encNat_apply,h]
  exact (Nat.size_le.mp hi).trans_le (Nat.pow_le_pow_right (by decide) (by unfold raw;omega))

theorem regular_lift {s : ℕ} {φ : Formula} (h : Regular (raw d) s φ) :
    Regular (size d) s (φ.relabel (liftName (width d))) := by
  intro C hc
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hl,hn,ha⟩ := h D hD
  refine ⟨by simpa [Clause.relabel] using hl,?_,?_⟩
  · simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst] using
      hn.map (Triples.addr_inj (width d))
  intro l h
  obtain ⟨l,ht,rfl⟩ := List.mem_map.mp h
  exact raise_length (ha l ht)

theorem fixed_regular (hd : 0 < d) (v : BitString d) : Regular (size d) 2 (fixed v) :=
  regular_lift fun C hc => Anchors.head_regular hd v C (List.mem_append.mpr (.inl hc))

theorem links_regular (d : ℕ) : Regular (size d) 3 (links d) :=
  regular_lift (Anchors.tail_regular d)
end QGCT.Swap
