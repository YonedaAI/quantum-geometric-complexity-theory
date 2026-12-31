module

public import QGCT.Swap.Aligned

/-!
# Lengths and regularity of the fixed query region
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

def lane (i : ℕ) := i = 1 ∨ i = 2 ∨ i = 4
def block (d : ℕ) := 2 * delta (size d)+1
def length (d : ℕ) := (8+d)*block d + 4*d*(3*delta (size d)+1)

theorem control_regular {i : ℕ} (hi : lane i) (d : ℕ) :
    Regular (size d) 2 (control d i) := by
  intro C hc
  have h := Catalog.Split.Parity.gap d
  simp only [control,prefixForm,CNF.relabel,List.map_append,List.mem_append] at hc
  rcases hc with hh|hs
  · obtain ⟨a,b,he⟩ : ∃ a b, i = Triples.Front.select a b := by
      rcases hi with rfl|rfl|rfl
      · exact ⟨false,false,rfl⟩
      · exact ⟨true,false,rfl⟩
      exact ⟨true,true,rfl⟩
    rw [he] at hh
    exact Triples.Front.reg_start (width d) 0 a b _ (List.mem_append.mpr (.inl hh))
  simp only [stop,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact ⟨rfl,Anchors.regular_bin _ _ ((Triples.addr_inj _).ne
      (by unfold Catalog.Split.Parity.parity;omega))
      (raise_length (state_length (Nat.zero_le d))) (Triples.addr_low _ (by decide))⟩
  exact ⟨rfl,Anchors.regular_bin _ _ ((Triples.addr_inj _).ne
    (by unfold Catalog.Split.Parity.parity;omega))
    (raise_length (state_length (le_refl d))) (Triples.addr_low _ (by decide))⟩

theorem header_regular (hd : 0 < d) {i : ℕ} (hi : lane i) (v : BitString d) :
    Regular (size d) 2 (header v i) := by
  intro C hc
  rcases List.mem_append.mp hc with hh|hf
  · exact control_regular hi d _ hh
  exact fixed_regular hd v _ hf

theorem links_length (d : ℕ) : (links d).length = 4*d := by
  rw [links,CNF.relabel,List.length_map,Anchors.links,series,List.length_flatten,
    List.map_ofFn,List.sum_ofFn]
  simp [link,Nat.mul_comm]

theorem word_length (hd : 0 < d) (v : BitString d) {i : ℕ} (hi : lane i) :
    (word v i).length = length d := by
  rw [word,split,concat,List.length_append,Triples.block_length (header_regular hd hi v),
    Triples.block_length (links_regular d),links_length]
  have hh : (header v i).length = 8+d := by
    simp [header,control,fixed,CNF.relabel,prefixForm,Triples.Front.head,stop,Anchors.bits_list]
    omega
  rw [hh]
  rfl
end QGCT.Swap
