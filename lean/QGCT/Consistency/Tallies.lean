module

public import QGCT.Consistency.OutputTape

/-!
# General side information in the crossing count

Instead of assuming every address must be identified solely by
the run, allow arbitrary extra bits chosen separately on each
input and at each boundary. They lower the height parameter only
once each, even if there are many crossings.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {α β : Type*} [Fintype α] [Fintype β] {index : α → Name d}
  {extra : Position d → α → BitString K} {w : Position d → α → List β}

theorem append_inj {u v : BitString n} {x y : BitString m}
    (he : Fin.append u x = Fin.append v y) : u = v ∧ x = y := by
  constructor
  · funext i
    simpa only [Fin.append_left] using congrFun he (Fin.castAdd _ i)
  funext i
  simpa only [Fin.append_right] using congrFun he (Fin.natAdd _ i)

theorem aggregate (hh : h ≤ d) (hs : 2^(h+K) ≤ Fintype.card α)
    (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : ∀ a, Function.Injective fun i => (side a (index i),extra a i,w a i)) :
    Fintype.card α * (8 * (h * (h-1))) ≤
      b * ∑ i, ∑ a : Position d, (w a i).length := by
  rw [← weight hh,mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  have hu : Function.Injective (fun i => (Fin.append (side a (index i)) (extra a i),w a i)) := by
    intro i j he
    obtain ⟨hs,hw⟩ := Prod.mk.inj he
    obtain ⟨he,he'⟩ := append_inj hs
    exact hi a (Prod.ext he (Prod.ext he' hw))
  have hw := total_length (h := h+K) (S := univ) (w := w a)
    (u := fun i => Fin.append (side a (index i)) (extra a i)) hb hb'
    (Set.injOn_of_injective hu) (by simpa only [card_univ] using hs)
  simpa only [card_univ,Nat.add_sub_add_right] using hw

theorem area (hh : h ≤ d) (hs : 2^(h+K) ≤ Fintype.card α)
    (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : ∀ a, Function.Injective fun i => (side a (index i),extra a i,w a i))
    (ht : ∀ i, ∑ a : Position d, (w a i).length ≤ T) :
    8 * (h * (h-1)) ≤ b*T := by
  apply Nat.le_of_mul_le_mul_left _ (lt_of_lt_of_le (Nat.two_pow_pos _) hs)
  refine (aggregate hh hs hb hb' hi).trans ?_
  calc
    _ ≤ b * ∑ _ : α, T := Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => ht i))
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring

variable {R : Finset (Name d)} {u : Position d → ↥R → BitString K}
    {v : Position d → ↥R → List (Symbol k Q T S)}

theorem charge [Finite Q] (hs : 2^(h+K) ≤ R.card)
    (hi : ∀ a, Function.Injective fun i : ↥R => (side a i.val,u a i,v a i))
    (ht : ∀ i, ∑ a : Position d, (v a i).length ≤ T) :
    8 * (h * (h-1)) ≤ costBits k Q T S*T := by
  let _ := Fintype.ofFinite Q
  have hb : 0 < costBits k Q T S := by
    have hz : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  exact area ((Nat.le_add_right h K).trans (height_bound hs)) (by simpa using hs)
    (card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q) hb hi ht

end QGCT.Consistency.Messages
