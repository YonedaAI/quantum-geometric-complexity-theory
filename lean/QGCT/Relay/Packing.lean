module

public import QGCT.Relay.Fresh

/-!
# Satisfiability survives fresh pins and witness supports become orthogonal
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

theorem tag_sat (x : Word) (j : ℕ) : tag x j ∈ sat.language ↔ x ∈ sat.language := by
  rw [semantics,semantics,read_tag]
  simp only [CNF.eval_append,Bool.and_eq_true,locks_eval]
  constructor
  · rintro ⟨τ,_,h⟩
    exact ⟨τ,h⟩
  rintro ⟨τ,h⟩
  let s (v : ℕ) := if v < 2^x.length then τ v else j.testBit (v-2^x.length)
  refine ⟨s,fun i _ => ?_,?_⟩
  · simp [s]
  exact (CNF.eval_congr (σ:=s) fun v hv => ite_eq_left (fresh hv)).trans h

theorem same_vars (x : Word) (j k : ℕ) : (formula (tag x j)).vars = (formula (tag x k)).vars := by
  rw [read_tag,read_tag,CNF.vars,CNF.vars]
  simp only [List.flatten_append,List.map_append]
  congr 1
  unfold locks
  induction List.range x.length with
  | nil => rfl
  | cons i t ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih,pin]

def row (n : ℕ) (x : Word) (w : BitString n) := sat.check (x,List.ofFn w)

theorem tag_disjoint {x : Word} {j k : ℕ} (hj : j < 2^x.length) (hk : k < 2^x.length)
    {w : BitString n} (hu : row n (tag x j) w = true) (hv : row n (tag x k) w = true) :
    j = k := by
  let τ := SAT.assignment (formula (tag x j)) (List.ofFn w)
  have he : SAT.assignment (formula (tag x k)) (List.ofFn w) = τ := by
    funext v
    unfold τ SAT.assignment
    rw [same_vars x k j]
  rw [row,sat_check,SAT.verifier] at hu hv
  change CNF.eval τ (formula (tag x j)) = true at hu
  change CNF.eval (SAT.assignment (formula (tag x k)) _) (formula (tag x k)) = true at hv
  rw [he] at hv
  rw [read_tag,CNF.eval_append,Bool.and_eq_true,locks_eval] at hu hv
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < x.length
  · exact (hu.1 i hi).symm.trans (hv.1 i hi)
  have hl : 2^x.length ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (hj.trans_le hl),Nat.testBit_lt_two_pow (hk.trans_le hl)]
end QGCT.Relay
