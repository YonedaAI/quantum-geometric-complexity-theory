module

public import QGCT.Sight.Widths
public import QGCT.Sight.Public

/-!
# Exact disjointness on the full witness register of the fixed SAT verifier
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Sight

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Catalog.Split
variable {n : ℕ}

abbrev Label (n : ℕ) := BitString (n+1)
abbrev Address (n : ℕ) := BitString (length n)

def label (w : Address n) : Label n := fun i => w (Fin.castAdd (spare n) i)
def ticket (z : Label n) (u : BitString (spare n)) : Address n := Fin.append z u
def payload (w : Address n) : BitString (spare n) := fun i => w (Fin.natAdd (n+1) i)

@[simp] theorem label_ticket (z : Label n) (u : BitString (spare n)) :
    label (ticket z u) = z := funext (Fin.append_left z u)

@[simp] theorem payload_ticket (z : Label n) (u : BitString (spare n)) :
    payload (ticket z u) = u := funext (Fin.append_right z u)

theorem ticket_label (w : Address n) : ticket (label w) (payload w) = w :=
  Fin.append_castAdd_natAdd

def oracle (z : Label n) (b : Bool) (w : Address n) : Bool :=
  sat.check (word z b,List.ofFn w)

def yes (z : Label n) := oracle z (z 0)
def no (z : Label n) := oracle z (!z 0)

theorem observed (z : Label n) (b : Bool) (w : Address n) :
    oracle z b w = true ↔ b = z 0 ∧ label w = z := by
  rw [oracle,check]
  have he : takeAssignment (n:=n+1) (List.ofFn w) = label w := by
    funext i
    have hi : i.val < (List.ofFn w).length := by
      rw [List.length_ofFn]
      exact (Fin.castAdd (spare n) i).isLt
    simp only [takeAssignment,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem_ofFn]
    rfl
  rw [he]

@[simp] theorem yes_iff (z : Label n) (w : Address n) :
    yes z w = true ↔ label w = z := by simp [yes,observed]

@[simp] theorem no_zero (z : Label n) (w : Address n) : no z w = false := by
  apply Bool.eq_false_iff.mpr
  rw [no,ne_eq,observed]
  cases z 0 <;> simp

theorem disjoint {z t : Label n} {w : Address n}
    (hz : yes z w = true) (ht : yes t w = true) : z = t :=
  ((yes_iff _ _).mp hz).symm.trans ((yes_iff _ _).mp ht)
end QGCT.Sight
