module

public import QGCT.Consistency.Square

/-!
# Short gaps in the delimiter code

A fragment uses only names 0 through 3. Prescribing those four
values makes its decoded formula true exactly on the designated
parity. Each finite certificate checks the real delimiter
boundaries, names and four evaluations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


def Pattern (d : ℕ) (x y z : Word) (σ : Assignment) (e : Bool) :=
  x.length ≤ 9 ∧ y.length+1 = d ∧ z.length ≤ 11 ∧
    ∀ a b : Bool, let w := fill x y z a b
      (scan w).flatMap delimit = w ∧
      (raw w).vars.all (· < 4) = true ∧ (CNF.eval σ (raw w) = true ↔ (a ^^ b) = e)

instance {σ : Assignment} : Decidable (Pattern d x y z σ e) := by unfold Pattern; infer_instance

def letters (s : String) : Word := s.toList.map (· == '1')

def Small (d : ℕ) := ∃ x y z σ e, Pattern d x y z σ e

theorem small (hd : 1 ≤ d) (hl : d < 9 ∨ d % 2 = 0 ∧ d < 18) : Small d := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨letters "111111",letters "",letters "011110",Nat.testBit 2,true,by decide⟩
  · exact ⟨letters "101111111",letters "1",letters "11111110110",Nat.testBit 9,true,by decide⟩
  · exact ⟨letters "111111111",letters "11",letters "111110110",Nat.testBit 2,false,by decide⟩
  · exact ⟨letters "11",letters "111",letters "1111100",Nat.testBit 0,true,by decide⟩
  · exact ⟨letters "11",letters "1111",letters "0100",Nat.testBit 2,true,by decide⟩
  · exact ⟨letters "1111111",letters "11101",letters "111011100",Nat.testBit 1,true,by decide⟩
  · exact ⟨letters "1101111",letters "111111",letters "1111100",Nat.testBit 0,false,by decide⟩
  · exact ⟨letters "10",letters "1111111",letters "0100",Nat.testBit 2,false,by decide⟩
  · exact ⟨letters "111101111",letters "111111011",letters "111110110",Nat.testBit 2,false,by decide⟩
  · exact ⟨letters "11",letters "11111111111",letters "111111100",Nat.testBit 0,true,by decide⟩
  · exact ⟨letters "1",letters "1111111110111",letters "11110",Nat.testBit 3,false,by decide⟩
  · exact ⟨letters "10",letters "111111111111111",letters "100",Nat.testBit 2,true,by decide⟩

theorem Pattern.eval {σ : Assignment} (h : Pattern d x y z σ e)
    (a b : Bool) (τ : Assignment) (ht : Agrees τ σ) :
    CNF.eval τ (raw (fill x y z a b)) = true ↔ (a ^^ b) = e := by
  obtain ⟨_,hv,he⟩ := h.2.2.2 a b
  rw [CNF.eval_congr (τ := σ) (fun v h => ht v (of_decide_eq_true (List.all_eq_true.mp hv v h)))]
  exact he

end Window

end Locks

end QGCT.Consistency
