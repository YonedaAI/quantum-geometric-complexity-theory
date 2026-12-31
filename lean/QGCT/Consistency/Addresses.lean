module

public import QGCT.Consistency.Assemble

/-!
# Passing between natural positions and bit-string coordinates

A sparse assignment specifies finitely many positions in the
whole word. An agreeing witness and either of its unmarked
one-bit changes are fixed points of the assignment map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix QGCT.Deletion QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


def segment (n p : ℕ) :=
  (univ : Finset (Fin n)).filter fun i => p+15 ≤ i.val ∧ i.val+17 ≤ n

theorem length (n p : ℕ) : (segment n p).card = n-p-31 := by
  have he : (segment n p).image Fin.val = Ico (p+15) (n-16) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨ha,by omega⟩
    intro h
    obtain ⟨ha,hb⟩ := mem_Ico.mp h
    exact mem_image.mpr ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,ha,by simpa using
      (show i+17 ≤ n by omega)⟩,rfl⟩
  have := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at this
  omega

def marks (h : Spread 55 B) (w : BitString n) : Marks where
  sites := B.image Fin.val
  want := fun i => if hi : i < n then w ⟨i,hi⟩ else false
  apart := by
    intro i hi j hj hij
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    have hh := h hl hm (Fin.ne_of_lt hij)
    unfold Far at hh
    omega

theorem room (hb : B ⊆ segment n p) (h : Spread 55 B) (w : BitString n) :
    Starts (marks h w) p ∧ Stops (marks h w) n := by
  have hh (k) (hk : k ∈ (marks h w).sites) : p+15 ≤ k ∧ k+17 ≤ n := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp (hb hi)).2
  constructor <;> intro k hk _ <;> have := hh k hk <;> omega

theorem bit_value (hw : List.ofFn u = z ++ x) (hl : z.length ≤ l.val) :
    bit x (l.val-z.length) = u l := by
  have he : bit (List.ofFn u) l.val = u l := by simp [bit]
  rw [hw,bit,List.getElem?_append_right hl] at he
  exact he

theorem marks_fit (hb : B ⊆ segment n z.length) (h : Spread 55 B)
    (hu : List.ofFn u = z ++ x) (hc : Matches (marks h w) z.length x) :
    setBits B w u = u := by
  funext l
  by_cases hl : l ∈ B
  · have hv := (mem_filter.mp (hb hl)).2.1
    have hi := congrArg List.length hu
    rw [List.length_ofFn,List.length_append] at hi
    have he : z.length+(l.val-z.length) = l.val := by omega
    have hm : z.length+(l.val-z.length) ∈ (marks h w).sites := by
      rw [he]
      exact mem_image_of_mem _ hl
    have hh := hc _ (by omega) hm
    rw [he] at hh
    rw [setBits,ite_eq_left hl,←bit_value hu (l := l) (by omega),bit,hh]
    simp [marks]
  exact ite_eq_right hl

theorem assign_update (hu : setBits B w u = u) (hl : l ∉ B) (a : Bool) :
    setBits B w (Function.update u l a) = Function.update u l a := by
  funext i
  by_cases hi : i = l
  · subst i
    simp [setBits,hl]
  simpa [setBits,Function.update_of_ne hi] using congrFun hu i

theorem updated (u : BitString n) (l : Fin n) (a : Bool) :
    List.ofFn (Function.update u l a) = (List.ofFn u).set l.val a := by
  apply List.ext_getElem (by simp)
  intro j hj _
  have h : j < n := by simpa using hj
  by_cases he : l.val = j
  · subst j
    simp
  have hh : (⟨j,h⟩ : Fin n) ≠ l := fun eq => he (congrArg Fin.val eq.symm)
  simp [he,hh]

theorem encode (h : x.length = n) : ∃ u : BitString n, List.ofFn u = x := by
  subst n
  exact ⟨x.get,List.ofFn_get x⟩

end QGCT.Consistency.Fragment
