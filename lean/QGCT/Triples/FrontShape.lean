module

public import QGCT.Triples.Front
public import QGCT.Triples.Lengths
public import QGCT.Triples.Cost

/-!
# An aligned address switch within the same quadratic budget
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

namespace Front
open ComputableInPolyTime

theorem word_time (a b : Bool) : ComputableInPolyTime
    (fun p : Formula × ℕ => word p.1 p.2 a b) (encProd encCNF encUnary) encBits := by
  have hr : ComputableInPolyTime (fun p : Formula × ℕ => record p.1 p.2 a b)
      (encProd encCNF encUnary) encCNF :=
    (listAppend (encClause encNat)).comp
      (((listAppend (encClause encNat)).comp ((const (head (select a b))).prod pins_time)).prod
        (body_time.comp (fst _ _)))
  have hg : ComputableInPolyTime
      (fun p : (Formula × ℕ) × ℕ => address (size p.1.1) p.2)
      (encProd (encProd encCNF encUnary) encNat) encNat :=
    binary_add' (binary_two_pow.comp (unary_add'
      (size_time.comp ((fst _ _).comp (fst _ _))) (const 4))) (snd _ _)
  have hh : ComputableInPolyTime (fun p : Formula × ℕ => expand p.1 p.2 a b)
      (encProd encCNF encUnary) encCNF := CNF.computableInPolyTime_relabelWithInput
    (α:=Formula × ℕ) (encIn:=encProd encCNF encUnary)
    (f:=fun p => address (size p.1)) (φ:=fun p => record p.1 p.2 a b)
    (encV:=encNat) (encW:=encNat) hr hg
  exact hh.encoding_comp

theorem addr_small (m : ℕ) {i : ℕ} (h : i ≤ 4) : (encNat (address m i)).length = m + 5 := by
  apply addr_length
  have := Nat.two_pow_pos m
  rw [pow_add]
  omega

theorem reg_start (m j : ℕ) (a b : Bool) : Regular (m+5) 2 (start m j a b) := by
  intro C hc
  have basic {u v : ℕ} (ha : u ≤ 4) (hb : v ≤ 4) (hne : u ≠ v) (c e : Bool) :=
    Anchors.regular_bin c e ((addr_inj m).ne hne) (addr_small m ha) (addr_small m hb)
  rcases List.mem_append.mp hc with hc|hc
  · simp only [head,CNF.relabel,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨rfl,?_⟩
    all_goals simp only [Clause.relabel,List.map_cons,List.map_nil,Prod.map_apply,id_eq]
    · exact basic (by cases a <;> cases b <;> decide) (by decide)
        (by cases a <;> cases b <;> decide) _ _
    all_goals exact basic (by decide) (by decide) (by decide) _ _
  exact Triples.reg_start m j a b _ (List.mem_append.mpr (.inl hc))

theorem word_length {φ : Formula} (h : φ.IsExactThreeDistinct) (j : ℕ) (a b : Bool) :
    (word φ j a b).length = span φ := by
  rw [word,split,concat,List.length_append,block_length (reg_start (size φ) j a b),
    block_length (reg_tail h)]
  simp only [start,tag,pins,head,tail,body,CNF.relabel,List.length_map,List.length_cons,
    List.length_nil,List.length_range,List.length_append,span]
  rw [Nat.add_comm 6]
end Front
end QGCT.Triples
