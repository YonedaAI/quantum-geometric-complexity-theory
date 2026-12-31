module

public import QGCT.Anchors.Entries

/-!
# Uniform address widths and the exact size of the binary record
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

open Consistency.Width

def pairLength (d : ℕ) := 16 * raw d + 21
def span (d : ℕ) := (d+3)*pairLength d + d*linkSize d

theorem regular_bin {i j : ℕ} (a b : Bool) (hne : i ≠ j)
    (hi : (encNat i).length = n) (hj : (encNat j).length = n) :
    ([(i,a),(j,b)].map Prod.fst).Nodup ∧ Aligned n [(i,a),(j,b)] := by
  simp only [Encoding.encNat_apply] at hi hj
  exact ⟨by simp [hne],by simp [Aligned,hi,hj]⟩

theorem head_regular (hd : 0 < d) (v : BitString d) :
    Regular (raw d) 2 (header v) := by
  intro C hc
  have hh (a b : Bool) := regular_bin a b
    (show Catalog.Split.Parity.parity d 0 ≠ Catalog.Split.Parity.parity d d by unfold Catalog.Split.Parity.parity;omega)
    (state_length (Nat.zero_le _)) (state_length le_rfl)
  simp only [header,bits_list,guard,List.mem_append,List.mem_ofFn,List.mem_cons,
    List.not_mem_nil,or_false] at hc
  rcases hc with ⟨i,rfl⟩|rfl|rfl|rfl
  · exact ⟨rfl,regular_bin _ _ (by unfold data Catalog.Split.Parity.parity;omega) (data_length i)
      (state_length (Nat.zero_le _))⟩
  all_goals exact ⟨rfl,hh _ _⟩

theorem tail_regular (d : ℕ) : Regular (raw d) 3 (links d) := by
  intro C hc
  simp only [links,series,List.mem_flatten,List.mem_ofFn] at hc
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hc
  have regular (a b : Bool) : (check d i true a b).length = 3 ∧
      ((check d i true a b).map Prod.fst).Nodup ∧
      Aligned (raw d) (check d i true a b) := by
    refine ⟨rfl,?_,?_⟩
    · simp [check,Catalog.Split.Parity.parity,data]
      omega
    intro l hl
    simp only [check,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact state_length i.isLt.le
    · exact data_length i
    exact state_length i.isLt
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact regular _ _

theorem pin_size (i : Fin d) (b : Bool) :
    (encCNF (pin d i b)).length = pairLength d := by
  have h₁ := state_length (Nat.zero_le d)
  have h₂ := data_length i
  simp only [Encoding.encNat_apply] at h₁ h₂
  simp [pin,encCNF,h₁,h₂,pairLength]
  ring

theorem guard_size (d : ℕ) : (encCNF (guard d)).length = 3*pairLength d := by
  have h₁ := state_length (Nat.zero_le d)
  have h₂ := state_length (le_refl d)
  simp only [Encoding.encNat_apply] at h₁ h₂
  simp [guard,encCNF,h₁,h₂,pairLength]
  ring

theorem fixed_size (v : BitString d) :
    (encCNF (fixedBits v)).length = d * pairLength d :=
  series_length _ (fun i => pin_size i _)

theorem source_size (v : BitString d) : (source v).length = span d := by
  rw [source,header,concat,concat,List.length_append,List.length_append,fixed_size,
    guard_size,links,series_length _ (fun i => link_length i true),span]
  ring
end QGCT.Anchors
