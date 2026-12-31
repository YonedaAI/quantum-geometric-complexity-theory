module

public import QGCT.Catalog.SATParityLength

/-!
# A fixed-length SAT panel with a middle segment of arbitrary large length

Positive unit clauses on reserved variables supply padding of lengths
11 and 19. The matrix of SAT labels is exactly the inner-product
matrix over the two independent binary inputs.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

variable {q : ℕ}

def filler (p q : ℕ) : CNF ℕ := pad p ++ series (fun _ : Fin q => atom 1 true)

def gapLength (p q : ℕ) := 11*p+19*q

def length (d p q : ℕ) := cost d + gapLength p q

def leftSize (d : ℕ) := 2*unitSize d+d*linkSize d

def word (p q : ℕ) (x y : BitString d) :=
  encCNF (chain x) ++ encCNF (filler p q) ++ encCNF (entries y)

theorem filler_length (p q : ℕ) : (encCNF (filler p q)).length = gapLength p q := by
  have he : (encCNF (atom 1 true)).length = 19 := by rw [atom_length]; rfl
  rw [filler,concat,List.length_append,← middle,middle_length,series_length _ (fun _ => he)]
  unfold gapLength
  omega

theorem word_length (x y : BitString d) :
    (word p q x y).length = length d p q := by
  simp only [word,List.length_append,chain_length,entries_length,filler_length,length,cost]
  omega

theorem word_sat (p q : ℕ) (x y : BitString d) :
    word p q x y ∈ sat.language ↔ x ⬝ᵥ y = true := by
  rw [sat_language]
  change cnfDecoder.decode (word p q x y) ∈ SAT ↔ _
  rw [word,← concat,← concat,cnfDecoder.decode_enc,mem_SAT]
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨τ,⟨hc,_⟩,he⟩
    exact necessary _ _ τ hc he
  intro h
  obtain ⟨hc,he⟩ := sufficient _ _ h
  refine ⟨assign x y,⟨hc,?_⟩,he⟩
  rw [filler,CNF.eval_append,Bool.and_eq_true_iff,eval_series]
  exact ⟨eval_pad _ (at_small _ _ (by decide)) _,fun _ => (eval_atom _ _ _).mpr
    (at_small _ _ (by decide))⟩

abbrev Mark (p q : ℕ) := Fin (gapLength p q)

def cut (d : ℕ) (r : Mark p q) := leftSize d + r.val

def first (x : BitString d) (r : Mark p q) :=
  encCNF (chain x) ++ (encCNF (filler p q)).take r.val

def lastPart (y : BitString d) (r : Mark p q) :=
  (encCNF (filler p q)).drop r.val ++ encCNF (entries y)

theorem inside (d : ℕ) (r : Mark p q) :
    1 ≤ cut d r ∧ cut d r < length d p q := by
  unfold cut leftSize length cost unitSize
  omega

theorem cut_inj (d : ℕ) : Function.Injective (@cut p q d) := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel he)

theorem split (x y : BitString d) (r : Mark p q) :
    first x r ++ lastPart y r = word p q x y := by
  simp only [first,lastPart,word,List.append_assoc]
  rw [← List.append_assoc (List.take _ _) (List.drop _ _),List.take_append_drop]

theorem first_length (x : BitString d) (r : Mark p q) :
    (first x r).length = cut d r := by
  simp [first,cut,chain_length,leftSize,filler_length]

theorem take (x y : BitString d) (r : Mark p q) :
    (word p q x y).take (cut d r) = first x r := by
  rw [← split x y r,List.take_left' (first_length _ _)]

theorem drop (x y : BitString d) (r : Mark p q) :
    (word p q x y).drop (cut d r) = lastPart y r := by
  rw [← split x y r,List.drop_left' (first_length _ _)]

end Parity

end QGCT.Catalog.Split
