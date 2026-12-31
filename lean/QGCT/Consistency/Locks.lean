module

public import QGCT.Consistency.Index
public import QGCT.Relay.Dichotomy

/-!
# Short independent verification tags

A common prefix of r unit clauses uses names of width r.size+3.
Distinct tags force disjoint witness supports even when the rest
of the two binary inputs is completely different. The first
occurrence convention in the actual SAT verifier is essential.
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

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

def slot (i : Fin r) := 2^(r.size+2) + i.val

def pin (u : BitString r) (i : Fin r) : Clause ℕ := [(slot i,u i)]

def locks (u : BitString r) : Formula := (List.finRange r).map (pin u)

def code (u : BitString r) : Word := encCNF (locks u)

def extent (r : ℕ) := r*(8*r.size+35)

theorem ltpow (r : ℕ) : r < 2^(r.size+2) :=
  (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem big (i : Fin r) : 3 < slot i :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r.size+2 by omega)).trans
    (Nat.le_add_right _ _)

theorem small (i : Fin r) (hd : r.size+3 ≤ d) : slot i < 2^d := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  rw [slot,pow_succ 2 (r.size+2)]
  have := ltpow r
  omega

theorem slot_injective : Function.Injective (@slot r) :=
  fun _ _ he => Fin.ext (Nat.add_left_cancel he)

theorem slot_size (i : Fin r) : (encNat (slot i)).length = r.size+3 :=
  number_length (d := r.size+2) ⟨i.val,i.isLt.trans (ltpow r)⟩

theorem pin_size (u : BitString r) (i : Fin r) : (encCNF [pin u i]).length = 8*r.size+35 := by
  change (encCNF (atom (slot i) (u i))).length = _
  rw [atom_length,slot_size]
  omega

theorem code_size (u : BitString r) : (code u).length = extent r := by
  have hx (s : List (Fin r)) : (encCNF (s.map (pin u))).length = s.length*(8*r.size+35) := by
    induction s with
    | nil => rw [List.length_nil,zero_mul]; rfl
    | cons i s ih =>
      rw [List.map_cons,← List.singleton_append,concat,List.length_append,pin_size,ih,
        List.length_cons,Nat.succ_mul s.length,Nat.add_comm]
  rw [code,locks,hx,List.length_finRange,extent]

theorem lock_values (u : BitString r) (τ : ℕ → Bool) :
    (locks u).eval τ = true ↔ ∀ i, τ (slot i) = u i := by
  rw [CNF.eval_eq_true_iff]
  simp [locks,pin,Clause.eval,Literal.eval]

theorem slots (u : BitString r) : (locks u).vars = (List.finRange r).map slot := by
  unfold locks CNF.vars
  induction List.finRange r with
  | nil => rfl
  | cons i s ih => simp [pin] at ih ⊢; exact ih

theorem first (u : BitString r) (x : Word) (i : Fin r) :
    (formula (code u ++ x)).vars.idxOf (slot i) = ((List.finRange r).map slot).idxOf (slot i) := by
  rw [code,Relay.read_prefix]
  have he (φ ψ : Formula) : (φ ++ ψ : Formula).vars = φ.vars ++ ψ.vars := by
    simp [CNF.vars]
  rw [he,slots,List.idxOf_append_of_mem (by simp)]

theorem read (u : BitString r) {w : BitString n}
    (hh : Relay.row n (code u ++ x) w = true) (i : Fin r) :
    (List.ofFn w).getD (((List.finRange r).map slot).idxOf (slot i)) false = u i := by
  let τ := SAT.assignment (formula (code u ++ x)) (List.ofFn w)
  change CNF.eval τ (formula (code u ++ x)) = true at hh
  rw [code,Relay.read_prefix,CNF.eval_append,Bool.and_eq_true,lock_values] at hh
  rw [← first u x]
  exact hh.1 i

theorem orthogonal {w : BitString n} (hu : Relay.row n (code u ++ x) w = true)
    (hv : Relay.row n (code v ++ y) w = true) : u = v :=
  funext fun i => (read u hu i).symm.trans (read v hv i)


end Locks

end QGCT.Consistency
