module

public import QGCT.Triples.Shape

/-!
# Exact length and a quadratic upper bound independent of the tag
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

variable {φ : Formula} {C : Clause ℕ}

theorem aligned_length (h : Aligned n C) :
    (delimit (code C)).length = C.length * delta n + 1 := by
  induction C with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons u C ih =>
    rw [cons_delimit,List.length_append,unitWord_length,h u List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),List.length_cons]
    ring

theorem block_length (h : Regular n r φ) :
    (encCNF φ).length = φ.length * (r*delta n + 1) := by
  induction φ with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons C φ ih =>
    obtain ⟨hl,_,ha⟩ := h C List.mem_cons_self
    rw [clause_cons,List.length_append,aligned_length ha,hl,
      ih (fun D hD => h D (List.mem_cons_of_mem _ hD)),List.length_cons]
    ring

def span (φ : Formula) :=
  (size φ+6)*(2*delta (size φ+5)+1) + (φ.length+φ.vars.length)*(3*delta (size φ+5)+1)
def upper (m : ℕ) := (m+6)*(2*delta (m+5)+1) + (m+m)*(3*delta (m+5)+1)

theorem word_length (h : φ.IsExactThreeDistinct) (j : ℕ) (a b : Bool) :
    (word φ j a b).length = span φ := by
  rw [word,split,concat,List.length_append,block_length (reg_start (size φ) j a b),
    block_length (reg_tail h)]
  simp only [start,tag,pins,frame,tail,body,CNF.relabel,List.length_map,List.length_cons,
    List.length_nil,List.length_range,List.length_append,span]

theorem span_lower (φ : Formula) : size φ ≤ span φ := by
  unfold span
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_mul_of_pos_right _ (by omega))
    (Nat.le_add_right _ _))

theorem span_upper (φ : Formula) : span φ ≤ upper (size φ) := by
  have hv := decoded (encCNF φ)
  rw [cnfDecoder.decode_enc] at hv
  have hl : φ.length ≤ size φ := by
    have hb : (frames (encCNF φ)).length = φ.length := by
      conv => rhs; rw [← cnfDecoder.decode_enc φ]
      exact (List.length_map ..).symm
    exact hb ▸ parts (encCNF φ)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add hl
    (show φ.vars.length ≤ size φ by unfold size; omega))) _
end QGCT.Triples
