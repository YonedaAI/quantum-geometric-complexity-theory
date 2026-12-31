module

public import QGCT.Consistency.ColumnIndex

/-!
# An integer form of the binary prefix-code bound

Pad each report out to the same total length using every possible
suffix. The expanded sets are disjoint. The elementary tangent
inequality at one power of two gives a sharp mean-length bound
without logarithms or real-valued entropy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Stack

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}

open QGCT.Consistency.Messages


variable {α : Type*} [Fintype α] {w : α → Word}

def Clear (w : α → Word) := ∀ i j x y, w i ++ x = w j ++ y → i = j

theorem as_bits (hx : x.length = m) : ∃ u : BitString m, List.ofFn u = x := by
  subst m
  exact ⟨x.get,List.ofFn_get _⟩

theorem Clear.kraft (H : Clear w) (hm : ∀ i, (w i).length ≤ m) :
    ∑ i, 2^(m-(w i).length) ≤ 2^m := by
  let U := (i : α) × BitString (m-(w i).length)
  have hs (p : U) : ∃ u : BitString m, List.ofFn u = w p.1 ++ List.ofFn p.2 :=
    as_bits (by rw [List.length_append,List.length_ofFn,Nat.add_sub_of_le (hm _)])
  choose f hf using hs
  have hi : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hh := (hf ⟨i,a⟩).symm.trans ((congrArg List.ofFn he).trans (hf ⟨j,b⟩))
    have h := H _ _ _ _ hh
    change i = j at h
    subst j
    have hab : a = b := List.ofFn_injective (List.append_cancel_left hh)
    rw [hab]
  simpa only [U,Fintype.card_sigma,BitString.card] using Fintype.card_le_of_injective f hi

theorem tangent (hh : h ≤ m) (i : ℕ) :
    (h+1)*2^(m-h) ≤ i*2^(m-h) + 2^(m-i) := by
  by_cases hi : h < i
  · exact (Nat.mul_le_mul_right _ hi).trans (Nat.le_add_right _ _)
  have ht : h+1 ≤ i+2^(h-i) := by
    have := Nat.lt_two_pow_self (n := h-i)
    omega
  rw [show m-i = h-i+(m-h) by omega,pow_add,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ ht

theorem Clear.mean (H : Clear w) (hs : 2^h ≤ Fintype.card α) :
    Fintype.card α*h ≤ ∑ i, (w i).length := by
  let m := h + ∑ i, (w i).length
  have hh : h ≤ m := Nat.le_add_right _ _
  have hm (i) : (w i).length ≤ m :=
    (single_le_sum (f := fun i => (w i).length) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
  have he := sum_le_sum (s := univ) (fun i _ => tangent hh (w i).length)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_mul] at he
  have hc : 2^m ≤ Fintype.card α*2^(m-h) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hs)
    rw [← pow_add,Nat.add_sub_of_le hh]
  have hx := he.trans (Nat.add_le_add_left ((H.kraft hm).trans hc) _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (m-h))
  apply Nat.le_of_add_le_add_right
  exact (show (Fintype.card α*h)*2^(m-h)+Fintype.card α*2^(m-h) =
    Fintype.card α*((h+1)*2^(m-h)) by ring).trans_le hx

end QGCT.Consistency.Stack
