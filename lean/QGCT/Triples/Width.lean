module

public import QGCT.Triples.Frame

/-!
# Regular binary headers with a common address width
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

variable {m i j : ℕ} {a b : Bool} {φ : Formula}

theorem addr_inj (m : ℕ) : Function.Injective (address m) := fun _ _ he =>
  Nat.add_left_cancel he

theorem addr_length (h : i < 2^(m+4)) :
    (encNat (address m i)).length = m + 5 :=
  Catalog.Split.number_length (d:=m+4) ⟨i,h⟩

theorem addr_low (m : ℕ) (h : i ≤ 2) : (encNat (address m i)).length = m + 5 := by
  apply addr_length
  have := Nat.two_pow_pos m
  rw [pow_add]
  omega

theorem addr_slot (h : i < m) : (encNat (address m (slot i))).length = m + 5 := by
  apply addr_length
  have := Nat.lt_two_pow_self (n:=m)
  rw [pow_add]
  unfold slot
  omega

theorem addr_lamp (a : Bool) (h : i < 2^m) :
    (encNat (address m (lamp i a))).length = m + 5 := by
  apply addr_length
  have := Nat.two_pow_pos m
  rw [pow_add]
  cases a <;> simp only [lamp,ite_true,Bool.false_eq_true,ite_false] <;> omega

def tag (m j : ℕ) := (pins m j).relabel (address m)
def start (m j : ℕ) (a b : Bool) := tag m j ++ (frame a b).relabel (address m)
def tail (φ : Formula) := (body φ).relabel (address (size φ))

theorem split (φ : Formula) (j : ℕ) (a b : Bool) :
    expand φ j a b = start (size φ) j a b ++ tail φ := by
  simp only [expand,record,start,tag,tail,CNF.relabel,List.map_append]

theorem reg_start (m j : ℕ) (a b : Bool) : Regular (m+5) 2 (start m j a b) := by
  have basic {u v : ℕ} (ha : u ≤ 2) (hb : v ≤ 2) (hne : u ≠ v) (c e : Bool) :=
    Anchors.regular_bin c e ((addr_inj m).ne hne) (addr_low m ha) (addr_low m hb)
  intro C hc
  simp only [start,tag,CNF.relabel,List.mem_append,List.mem_map,pins,List.mem_range,
    frame,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ⟨_,⟨i,hi,rfl⟩,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,Anchors.regular_bin _ _ ((addr_inj m).ne (by unfold slot; omega))
      (addr_slot hi) (addr_low m (by decide))⟩
  all_goals refine ⟨rfl,?_⟩
  all_goals simp only [Clause.relabel,List.map_cons,List.map_nil,Prod.map_apply, id_eq]
  all_goals exact basic (by decide) (by decide) (by decide) _ _
end QGCT.Triples
