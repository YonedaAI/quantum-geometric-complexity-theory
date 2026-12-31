module

public import QGCT.Catalog.SATCells
public import QGCT.Catalog.SATRank

/-!
# Sixteen distinct cuts at each information level

At level t the two diagonal samples have an allowed splice whenever
they agree on the d−t raw bits in a designated part of the address.
On the left we supply a suffix. On the right we supply a prefix.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

abbrev Position (d : ℕ) := Fin d × Bool × Fin 8

def level (a : Position d) := a.1.val + 1

def cut (p : ℕ) (a : Position d) :=
  if a.2.1 then 8*d + 19 + 11*p + 8*(d-level a) - a.2.2.val
  else 8*level a + a.2.2.val

theorem cut_bounds (p : ℕ) (a : Position d) :
    1 ≤ cut p a ∧ cut p a < span d p := by
  rcases a with ⟨u,b,r⟩
  cases b <;> simp [cut,span,level] <;> omega

theorem cut_inj (p : ℕ) : Function.Injective (@cut d p) := by
  rintro ⟨i,b,r⟩ ⟨j,c,s⟩ h
  cases b <;> cases c <;> simp [cut,level,Fin.ext_iff] at h ⊢ <;> omega

def hint (a : Position d) (i : Name d) : List Bool :=
  if a.2.1 then (digits i).take (d-level a) else (digits i).drop (level a)

theorem hint_length (a : Position d) (i : Name d) : (hint a i).length = d-level a := by
  unfold hint
  split <;> simp

def side (a : Position d) (i : Name d) : BitString (d-level a) :=
  (words (hint_length a i)).choose

theorem side_splice (p : ℕ) {a : Position d} {i j : Name d} (h : side a i = side a j) :
    (sample p i i).take (cut p a) ++ (sample p j j).drop (cut p a) = sample p i j := by
  have hh : hint a i = hint a j := by
    exact ((words (hint_length a i)).choose_spec.symm.trans
      (congrArg List.ofFn h)).trans (words (hint_length a j)).choose_spec
  rcases a with ⟨x,b,r⟩
  cases b
  · simp only [hint,Bool.false_eq_true,ite_false] at hh
    apply splice hh (u := 0) (by simp) (by omega)
    · simp [cut]
    simp [cut,level]
    omega
  simp only [hint,ite_true] at hh
  have hn (k : Name d) : (digits k).drop d = [] := List.drop_eq_nil_of_le (digits_length k).le
  apply splice ((hn i).trans (hn j).symm) hh (by omega)
  · simp [cut]
    omega
  simp [cut]

end QGCT.Catalog.Split
