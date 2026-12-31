module

public import QGCT.Consistency.Disjoint
public import QGCT.Catalog.SATPathSAT

/-!
# Canonical local tests from inner-product SAT panels

Only the first 4d+2 clauses may change. They have at most three
literals, no repetitions, and one common address width. The filler
and data suffixes are unchanged by all the tests.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

def suffix (p q : ℕ) (v : BitString d) := filler p q ++ entries v

theorem entries_eq (v : BitString d) :
    entries v = List.ofFn (fun i : Fin d => [(data d i.val,v i)]) := by
  unfold entries series atom
  rw [show (fun i : Fin d => [[(data d i.val,v i)]]) =
      (fun C => [C]) ∘ (fun i : Fin d => [(data d i.val,v i)]) from rfl,
    ← List.map_ofFn]
  generalize List.ofFn (fun i : Fin d => [(data d i.val,v i)]) = a
  induction a with
  | nil => rfl
  | cons b a ih => simp [ih]

theorem units (p q : ℕ) (v : BitString d) : Units (suffix p q v) := by
  intro C hC
  simp only [suffix,filler,pad,entries_eq,series,List.mem_append,List.mem_replicate,
    List.mem_flatten,List.mem_ofFn] at hC
  rcases hC with (⟨_,rfl⟩|⟨_,⟨_,rfl⟩,h⟩)|⟨_,rfl⟩
  · rfl
  · rw [atom,List.mem_singleton] at h
    rw [h]
    rfl
  rfl

theorem separated (d p q : ℕ) : Separated (@suffix d p q) := by
  constructor
  · intro x y he
    have hh := List.append_cancel_left he
    have hu : entries x = entries y := hh
    rw [entries_eq,entries_eq] at hu
    funext i
    exact (Prod.mk.inj (List.cons.inj (congrFun (List.ofFn_injective hu) i)).1).2
  intro x y
  simp only [suffix,concat,List.length_append,entries_length]

theorem suffix_size (p q : ℕ) (v : BitString d) :
    (encCNF (suffix p q v)).length = gapLength p q + d * unitSize d := by
  rw [suffix,concat,List.length_append,filler_length,entries_length]

theorem clean_link (i : Fin d) (v : Bool) (C : Clause ℕ) (hC : C ∈ link d i.val v) :
    Clean 3 (raw d) C := by
  have hc (x y : Bool) : Clean 3 (raw d) (check d i.val v x y) := by
    refine ⟨by simp [check],le_rfl,?_,?_⟩
    · simp [check,Parity.parity,data]
      omega
    intro a ha
    simp only [check,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact state_length i.isLt.le
    · exact data_length i
    exact state_length i.isLt
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl|rfl|rfl|rfl <;> exact hc _ _

theorem clean_chain (u : BitString d) (C : Clause ℕ) (hC : C ∈ chain u) :
    Clean 3 (raw d) C := by
  simp only [chain,atom,List.mem_append,List.mem_singleton,series,List.mem_flatten,
    List.mem_ofFn] at hC
  rcases hC with (rfl|⟨_,⟨i,rfl⟩,h⟩)|rfl
  · simpa [Clean] using state_length (d := d) (Nat.zero_le d)
  · exact clean_link i _ _ h
  simpa [Clean] using state_length (d := d) (le_refl d)

theorem count_chain (u : BitString d) : (chain u).length = 4*d+2 := by
  simp only [chain,atom,series,List.length_append,List.length_cons,List.length_nil,
    List.length_flatten,List.map_ofFn,Function.comp_def,link]
  simp
  omega

theorem root (u v : BitString d) (he : Parity.length d p q = m) :
    Band 3 (raw d) (4*d+2) m (suffix p q v) (word p q u v) := by
  refine ⟨chain u,?_,count_chain _,clean_chain _,0,?_⟩
  · simp only [Parity.word,suffix,concat,List.append_assoc]
  rw [zero_mul,add_zero,word_length,he]

def clear (F : Set Word) (d p q : ℕ) :=
  unbroken F 3 (raw d) (4*d+2) (Parity.length d p q) (@suffix d p q)

theorem clear_correct (h : v ∈ clear F d p q) (u : BitString d) :
    Right F (word p q u v) :=
  (root u v (p := p) (q := q) rfl).right (units p q v) (mem_filter.mp h).2


end Panel

end QGCT.Consistency
