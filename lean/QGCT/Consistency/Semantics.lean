module

public import QGCT.Consistency.Pair

/-!
# The answers to the two terminal queries

Correctness is fixed by the executable unit check. The parent
identity compares its reported bit with the disjunction of those
two answers at exactly one pair of child lengths.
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

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

theorem guard_ne (hd : 2 ≤ d) (i : Name d) : 3 < number i :=
  (show 4 ≤ 2^d from Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans
    (Nat.le_add_right _ _)

theorem child_sat (n p : ℕ) (i l : Name d) :
    entry (encCNF (([(n,true)] : Clause ℕ) :: lock)) p i l ∈ sat.language ↔
    ∃ τ : ℕ → Bool, (τ n = true ∧ τ 2 = false) ∧
      (τ (number i) = true ∧ (pad p).eval τ = true) ∧ τ (number l) = false := by
  rw [sat_language]
  change formula _ ∈ SAT ↔ _
  rw [decode_entry,mem_SAT]
  change CNF.Satisfiable ((atom n true ++ atom 2 false) ++ rest p i l) ↔ _
  simp only [rest,CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true_iff,eval_atom]

theorem no_false (p : ℕ) (i l : Name d) : entry no p i l ∉ sat.language := by
  rw [no,child_sat]
  rintro ⟨τ,⟨ha,hb⟩,_⟩
  simp [ha] at hb

theorem yes_correct (p : ℕ) (hd : 2 ≤ d) (i l : Name d) :
    entry yes p i l ∈ sat.language ↔ i ≠ l := by
  rw [yes,child_sat]
  constructor
  · rintro ⟨τ,_,⟨hi,_⟩,hl⟩ rfl
    simp [hi] at hl
  intro hil
  have hi := guard_ne hd i
  have hl := guard_ne hd l
  let τ : ℕ → Bool := fun x => decide (x ≠ number l ∧ x ≠ 2)
  exact ⟨τ,⟨by simp [τ,hl.ne],by simp [τ]⟩,
    ⟨by simp [τ,number_inj.ne hil,show number i ≠ 2 by omega],
      eval_pad _ (by simp [τ,(positive l).ne]) _⟩,by simp [τ]⟩

theorem top_correct (p : ℕ) (hd : 2 ≤ d) (i l : Name d) :
    entry top p i l ∈ sat.language ↔ i ≠ l := by
  rw [(pair p i l).correct,yes_correct p hd,or_iff_left (no_false p i l)]

theorem no_leaf (p : ℕ) (i l : Name d) : leaf (entry no p i l) = false :=
  Bool.eq_false_iff.mpr fun he => no_false p i l ((no_thin p i l).correct.mpr he)

theorem yes_leaf (p : ℕ) (hd : 2 ≤ d) (i l : Name d) :
    leaf (entry yes p i l) = true ↔ i ≠ l :=
  (yes_thin p i l).correct.symm.trans (yes_correct p hd i l)


end Frame

end QGCT.Consistency
