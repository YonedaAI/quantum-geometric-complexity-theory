module

public import QGCT.Consistency.BinaryRates

/-!
# Charging variable-length messages across many cuts

For each boundary the messages must be readable in the presence
of a later suffix. Each boundary has an uncharged allowance b.
The total excess over that allowance is charged on the actual
diagonal path. Equal messages force equal outputs on the entire
two-by-two square formed by the two addresses.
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


variable {w : Word} {R : Finset (Name d)} {L : Word → Word}

theorem staircase (hh : h ≤ d) :
    (∑ i ∈ range d, (h - (d-(i+1)))) = ∑ i ∈ range (h+1), i := by
  calc
    _ = ∑ i ∈ range (d-h+h), (h - (d-(i+1))) := by rw [Nat.sub_add_cancel hh]
    _ = _ := by
      rw [sum_range_add,sum_range_succ' (fun i => i) h,Nat.add_zero]
      have hz : (∑ i ∈ range (d-h), (h - (d-(i+1)))) = 0 :=
        sum_eq_zero (fun i hi => by have := mem_range.mp hi; omega)
      rw [hz,zero_add]
      exact sum_congr rfl fun i hi => by have := mem_range.mp hi; omega

theorem exact_weight (hh : h ≤ d) :
    ∑ a : Position d, (h - (d-level a)) = 8 * (h * (h+1)) := by
  rw [Fintype.sum_prod_type]
  simp only [level,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => h - (d-(i+1))),staircase hh]
  have hm := sum_range_id_mul_two (h+1)
  rw [Nat.add_sub_cancel] at hm
  rw [Nat.mul_comm (h+1) h] at hm
  omega

def Same (L : Word → Word) (w : Word) (p : ℕ) (i j : Name d) :=
  L (entry w p i i) = L (entry w p j j) ∧ Twins L w p i j

structure Account (L : Word → Word) (w : Word) (d p b t : ℕ) where
  report : Position d → Name d → Word
  bound : ∀ i, ∑ a, ((report a i).length-b) ≤ t
  agree : ∀ a i j x y, side a i = side a j →
    report a i ++ x = report a j ++ y → x = y ∧ Same L w p i j

def Account.ticket (C : Account L w d p b t) (R : Finset (Name d)) (a : Position d)
    (i : ↥R) : Word := List.ofFn (side a i.val) ++ C.report a i.val

theorem Account.clear (C : Account L w d p b t) (hv : Separates L w p R) (a : Position d) :
    Clear (C.ticket R a) := by
  intro i j x y he
  simp only [ticket,List.append_assoc] at he
  have hl := List.append_inj_left he (by simp)
  have hr := List.append_inj_right he (by simp)
  obtain ⟨_,_,h₁,h₂⟩ := C.agree a i.val j.val x y (List.ofFn_injective hl) hr
  exact Subtype.ext (hv _ i.property _ j.property h₁ h₂)

theorem Account.column (C : Account L w d p b t) (hv : Separates L w p R)
    (hr : 2^(h+b) ≤ R.card) (a : Position d) :
    R.card * (h-(d-level a)) ≤ ∑ i : ↥R, ((C.report a i.val).length-b) := by
  have hm := (C.clear hv a).mean (h := h+b) (by simpa using hr)
  rw [Fintype.card_coe] at hm
  have hx : (∑ i, (C.ticket R a i).length) ≤
      R.card * (d-level a+b) + ∑ i : ↥R, ((C.report a i.val).length-b) := by
    rw [show R.card = (univ : Finset ↥R).card by simp,← smul_eq_mul,← sum_const,
      ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [ticket,List.length_append,List.length_ofFn]
    omega
  have hu := hm.trans hx
  rw [Nat.mul_add,Nat.mul_add] at hu
  rw [Nat.mul_sub]
  omega

theorem Account.product (C : Account L w d p b t) (hv : Separates L w p R)
    (hr : 2^(h+b) ≤ R.card) : 8*(h*(h+1)) ≤ t := by
  have hd := (Nat.le_add_right h b).trans (height_bound hr)
  apply Nat.le_of_mul_le_mul_left _ ((Nat.two_pow_pos _).trans_le hr)
  rw [← exact_weight hd,mul_sum]
  apply (sum_le_sum (fun a _ => C.column hv hr a)).trans
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => C.bound i.val)).trans_eq (by
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe])

theorem Account.ceiling (C : Account L w d p b t) (ht : t < 8*(h*(h+1))) :
    Ceiling L w d p (h+b) :=
  fun _ hv => lt_of_not_ge (fun hr => ht.not_ge (C.product hv hr))

end QGCT.Consistency.Stack
