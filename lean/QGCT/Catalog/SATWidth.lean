module

public import QGCT.Catalog.SATCode

/-!
# The charged snapshot width bounds the whole transition table

A width of u bits allows strictly fewer than 2^u transition keys
and fewer than 2^(u+2) different actions. All tape counts and state
counts fit alongside this table in at most (u+5) 2^u bits.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Census

open Paired

variable {q u : ℕ}

def FitsWidth (k q u : ℕ) := 3*(q+1)*16^k < 2^u

theorem of_run {x y : List Bool} (H : M.ComputesInTimeAndSpace x y T S)
    (hh : costBits k Q T S ≤ u) : FitsWidth k (Nat.card Q) u := by
  let s := min S (k*(T+1))
  let a := 3 * (Nat.card Q + 1)
  have hs : k ≤ s := (runsInSpace_effective M H).2
  have hn : 3*k ≤ 3*k*Nat.size (s+1) :=
    Nat.le_mul_of_pos_right _ (Nat.size_pos.mpr (Nat.succ_pos _))
  have hx : Nat.size a + 4*k ≤ u := by
    change Nat.size a + 3*k*Nat.size (s+1) + 2*s ≤ u at hh
    omega
  have ha : a < 2^a.size := Nat.size_le.mp le_rfl
  calc
    _ < 2^a.size * 16^k := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = 2^(a.size + 4*k) := by rw [pow_add,pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hx

theorem FitsWidth.keys (H : FitsWidth k q u) : 3*q*3^k < 2^u :=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
    (Nat.pow_le_pow_left (by decide) _)) H

theorem FitsWidth.values (H : FitsWidth k q u) : 9*(q+1)*12^k < 2^(u+2) := by
  rw [pow_add]
  unfold FitsWidth at H
  calc
    _ ≤ 9*(q+1)*16^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3*(q+1)*16^k*3 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right H (by decide) |>.trans_le
      (Nat.mul_le_mul_left _ (by decide))

theorem FitsWidth.states (H : FitsWidth k q u) : q < 2^u := by
  have h := H.keys
  have hn : 3*q ≤ 3*q*3^k := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem FitsWidth.tapes (H : FitsWidth k q u) : k < 2^u := by
  unfold FitsWidth at H
  exact (Nat.lt_pow_self (by decide : 1 < 16)).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 3*(q+1))).trans_lt H)

def entries (u : ℕ) := 2^(u+(u+2)*2^u)

theorem FitsWidth.programs (H : FitsWidth k q u) : Fintype.card (Program k q) ≤ entries u := by
  rw [program_card,entries,pow_add,pow_mul 2 (u+2)]
  exact Nat.mul_le_mul H.states.le
    ((Nat.pow_le_pow_left H.values.le _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) H.keys.le))

def FitsWidth.index (H : FitsWidth k q u) : Program k q ↪ Fin (entries u) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact H.programs))

abbrev Index (u : ℕ) := Fin (2^u) × Fin (2^u) × Fin (entries u)

def bits (u : ℕ) := 3*u+(u+2)*2^u

theorem indices (u : ℕ) : Fintype.card (Index u) = 2^(bits u) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,entries,bits,
    ← pow_add,← pow_add]
  congr 1
  omega

def stamp (H : FitsWidth k q u) (M : MultiTapeTM k Bool (Fin q)) : Index u :=
  (⟨k,H.tapes⟩,⟨q,H.states⟩,H.index (encode M))

theorem stamp_eq {k' q' : ℕ} {H : FitsWidth k q u} {H' : FitsWidth k' q' u}
    {A : MultiTapeTM k Bool (Fin q)} {B : MultiTapeTM k' Bool (Fin q')}
    (he : stamp H A = stamp H' B) (x y : List Bool) : A.Computes x y ↔ B.Computes x y := by
  have hk : k = k' := congrArg (fun z => z.1.val) he
  have hq : q = q' := congrArg (fun z => z.2.1.val) he
  subst k' q'
  have ha : A = B := encode_inj (H.index.injective (congrArg (fun z => z.2.2) he))
  rw [ha]

end Census

end QGCT.Catalog.Split
