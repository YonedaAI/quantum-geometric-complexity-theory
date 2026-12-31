module

public import QGCT.Consistency.Control

/-!
# A single binary clause and two unit-clause children

The preamble fixes one of its two positive literals to false. Its
right deletion is then inconsistent. The other deletion leaves only
the two-name comparison. The two deleted spans both have length 26.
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

def tag : Clause ℕ := [(2,true),(3,true)]

def lock : Formula := atom 2 false

def top : Word := encCNF (tag :: lock)

def yes : Word := encCNF (([(3,true)] : Clause ℕ) :: lock)

def no : Word := encCNF (([(2,true)] : Clause ℕ) :: lock)

def rest (p : ℕ) (i l : Name d) : Formula :=
  atom (number i) true ++ pad p ++ atom (number l) false

theorem top_size : top.length = 80 := by decide
theorem yes_size : yes.length = 54 := by decide
theorem no_size : no.length = 54 := by decide

theorem rest_eq (p : ℕ) (i l : Name d) : encCNF (rest p i l) = sample p i l := by
  simp only [rest,concat,sample,head,middle,tail]

theorem decode_entry (φ : Formula) (p : ℕ) (i l : Name d) :
    formula (entry (encCNF φ) p i l) = φ ++ rest p i l := by
  rw [entry,← rest_eq,← concat,decode]

theorem canonical_entry (φ : Formula) (p : ℕ) (i l : Name d) :
    encCNF (formula (entry (encCNF φ) p i l)) = entry (encCNF φ) p i l := by
  rw [decode_entry,concat,rest_eq,entry]

theorem pair (p : ℕ) (i l : Name d) :
    Deletion.Split (entry top p i l) (entry yes p i l) (entry no p i l) := by
  have he := canonical [] (lock ++ rest p i l) (2,true) (3,true) []
  rw [entry,entry,entry,← rest_eq,top,yes,no,← concat,← concat,← concat]
  exact he

theorem not_thin (p : ℕ) (i l : Name d) : ¬ Thin (entry top p i l) := by
  intro hh
  unfold Thin top at hh
  rw [decode_entry] at hh
  have := hh tag (by simp)
  simp [tag] at this

theorem thin_child (p : ℕ) (i l : Name d) (n : ℕ) :
    Thin (entry (encCNF (([(n,true)] : Clause ℕ) :: lock)) p i l) := by
  unfold Thin
  rw [decode_entry]
  intro C hc
  simp only [rest,lock,pad,atom,List.mem_append,List.mem_cons,
    List.mem_replicate,List.not_mem_nil,or_false] at hc
  rcases hc with (rfl|rfl)|((rfl|⟨_,rfl⟩)|rfl) <;> exact le_rfl

theorem yes_thin (p : ℕ) (i l : Name d) : Thin (entry yes p i l) := thin_child p i l 3

theorem no_thin (p : ℕ) (i l : Name d) : Thin (entry no p i l) := thin_child p i l 2

theorem siblings (p : ℕ) (i l : Name d) : entry yes p i l ≠ entry no p i l := by
  intro hh
  have he := congrArg formula hh
  rw [yes,no,decode_entry,decode_entry] at he
  simp at he

theorem rest_injective {i' l' : Name d} (he : sample p i l = sample p i' l') :
    i = i' ∧ l = l' := by
  have hh := congrArg cnfDecoder.decode he
  rw [decoded_sample,decoded_sample] at hh
  simp [atom] at hh
  exact ⟨number_inj hh.1,number_inj hh.2⟩


end Frame

end QGCT.Consistency
