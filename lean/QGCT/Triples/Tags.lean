module

public import QGCT.Triples.Basis

/-!
# Orthogonality of witness supports and permanence under suffix changes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

variable {m i j : ℕ} {a b c e : Bool} {φ ψ : Formula}

theorem tag_injective (hi : i < 2^m) (hj : j < 2^m)
    (h : ∀ k < m, i.testBit k = j.testBit k) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · exact h k hk
  have hl : 2^m ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)
  rw [Nat.testBit_lt_two_pow (hi.trans_le hl),Nat.testBit_lt_two_pow (hj.trans_le hl)]

theorem permanent (hi : i < 2^m) (hj : j < 2^m)
    (h : encCNF (tag m i ++ φ) = encCNF (tag m j ++ ψ)) : i = j := by
  have he := congrArg cnfDecoder.decode h
  simp only [cnfDecoder.decode_enc] at he
  have hu := List.append_inj_left he (by simp [tag,pins,CNF.relabel])
  apply tag_injective hi hj
  intro k hk
  have eq := congrArg (fun t : Formula => t[k]?) hu
  simp only [tag,pins,CNF.relabel,List.getElem?_map,List.getElem?_range,hk,
    Option.map_some,Option.some.injEq] at eq
  exact congrArg Prod.snd (List.cons.inj eq).1

theorem names (φ : Formula) (i j : ℕ) (a b c e : Bool) :
    (expand φ i a b).vars = (expand φ j c e).vars := by
  rw [expand,expand,CNF.vars_relabel,CNF.vars_relabel]
  have ha (A B : Formula) : (A ++ B).vars = A.vars ++ B.vars := by simp [CNF.vars]
  simp only [record,ha,show (frame a b).vars = (frame c e).vars by rfl]
  have he : (pins (size φ) i).vars = (pins (size φ) j).vars := by
    unfold pins CNF.vars
    induction List.range (size φ) with
    | nil => rfl
    | cons u t ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  rw [he]

theorem tag_read {w : BitString n} (h : Relay.row n (word φ j a b) w = true)
    (k : ℕ) (hk : k < size φ) :
    SAT.assignment (expand φ j a b) (List.ofFn w) (address (size φ) (slot k)) =
      j.testBit k := by
  change CNF.eval (SAT.assignment (cnfDecoder.decode (word φ j a b)) (List.ofFn w))
    (cnfDecoder.decode (word φ j a b)) = true at h
  rw [word,cnfDecoder.decode_enc,expand,CNF.eval_relabel,record_eval] at h
  exact h.2.2.2.2.1 k hk

theorem disjoint {w : BitString n} (hi : i < 2^size φ) (hj : j < 2^size φ)
    (hu : Relay.row n (word φ i a b) w = true)
    (hv : Relay.row n (word φ j c e) w = true) : i = j := by
  apply tag_injective hi hj
  intro k hk
  rw [← tag_read hu k hk,← tag_read hv k hk,SAT.assignment,SAT.assignment,names φ i j a b c e]
end QGCT.Triples
