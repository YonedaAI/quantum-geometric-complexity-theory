module

public import QGCT.Consistency.Terminator

/-!
# Fitting a terminating record into the same snapshot price

The canonical snapshot reserves three possible output states.
The pulse at an actual boundary uses only two. The resulting
fraction of unused codes pays for the record terminator while
retaining the original bit budget at every crossing.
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


abbrev Weak (k : ℕ) (Q : Type) (S : ℕ) :=
  Option Q × Bool × (Fin k → Fin (S+1)) ×
    ((ab : ValidTapeBounds k S) × ((i : Fin k) →
      Fin ((ab.val i).1.val+(ab.val i).2.val+1) → Option Bool))

def pack (v : CanonicalSnapshot k Q S) : Weak k Q S :=
  (v.1,decide (v.2.1 = 2),v.2.2)

def unpack (v : Weak k Q S) : CanonicalSnapshot k Q S :=
  (v.1,if v.2.1 then 2 else 1,v.2.2)

theorem budget_ge (k : ℕ) (Q : Type) (S : ℕ) : 2 ≤ snapshotBitBudget k Q S := by
  have h : 1 < Nat.size (3*(Nat.card Q+1)) := Nat.lt_size.mpr (by omega)
  unfold snapshotBitBudget
  omega

theorem cardinal (k : ℕ) (Q : Type) [Fintype Q] (S : ℕ) :
    3*Fintype.card (Weak k Q S) = 2*Fintype.card (CanonicalSnapshot k Q S) := by
  simp only [Weak,CanonicalSnapshot,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

theorem fits_chunk (k : ℕ) (Q : Type) [Finite Q] (S : ℕ) :
    Nonempty (Weak k Q S ↪ Chunk (snapshotBitBudget k Q S-2)) := by
  let _ := Fintype.ofFinite Q
  apply Function.Embedding.nonempty_of_card_le
  unfold Chunk
  conv_rhs => rw [Fintype.card_prod,Fintype.card_fin,BitString.card]
  have hx := cardinal k Q S
  have hy := card_canonicalSnapshot_lt_two_pow k S Q
  have he : 2^snapshotBitBudget k Q S = 2^(snapshotBitBudget k Q S-2)*4 := by
    rw [show 4 = 2^2 by rfl,← pow_add,Nat.sub_add_cancel (budget_ge _ _ _)]
  omega

def packer (k : ℕ) (Q : Type) [Finite Q] (S : ℕ) :
    Weak k Q S ↪ Chunk (snapshotBitBudget k Q S-2) := Classical.choice (fits_chunk k Q S)

variable {c c' : ℕ} {V : Fin c → WorkOutputSnap k Bool Q}
  {W : Fin c' → WorkOutputSnap k Bool Q} {out out' : Word}

theorem frame_ok (H : Valid V out K S) (i : Fin c) : unpack (pack (H.frame i)) = H.frame i := by
  have h : (H.frame i).2.1 = 1 ∨ (H.frame i).2.1 = 2 := by
    change encodeSmallOutput [pulse K (progress V) i] = 1 ∨
      encodeSmallOutput [pulse K (progress V) i] = 2
    cases pulse K (progress V) i <;> decide
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  obtain h|h := h <;> simp [unpack,pack,h]

theorem log_ok (H : Valid V out K S) : (H.log.map pack).map unpack = H.log := by
  rw [Valid.log,List.map_ofFn,List.map_ofFn]
  exact congrArg List.ofFn (funext (frame_ok H))

variable [Finite Q]

def encoded (H : Valid V out K S) : Word :=
  chunks ((H.log.map pack).map (packer k Q S))

theorem encoded_length (H : Valid V out K S) :
    (encoded H).length = 2+snapshotBitBudget k Q S*c := by
  rw [encoded,chunks_length,List.length_map,List.length_map,H.length,
    Nat.sub_add_cancel (budget_ge _ _ _)]

theorem encoded_eq (H : Valid V out K S) (D : Valid W out' K S)
    (he : encoded H ++ x = encoded D ++ y) : H.log = D.log ∧ x = y := by
  obtain ⟨hs,hxy⟩ := chunks_eq _ _ he
  have hu := List.map_injective_iff.mpr (packer k Q S).injective hs
  exact ⟨(log_ok H).symm.trans ((congrArg (List.map unpack) hu).trans (log_ok D)),hxy⟩

end QGCT.Consistency.Stack
