module

public import QGCT.Sight.Cylinders

/-!
# Exact Born probabilities on complete SAT witness states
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

def successful (z : Label n) :
    BitString (spare n) ≃ {w : Address n // yes z w = true} where
  toFun u := ⟨ticket z u, by simp⟩
  invFun w := payload w.1
  left_inv := payload_ticket z
  right_inv w := by
    apply Subtype.ext
    change ticket z (payload w.val) = w.val
    exact (congrArg (fun t => ticket t (payload w.val)) ((yes_iff _ _).mp w.2).symm).trans
      (ticket_label w.1)

theorem accepted (z : Label n) : Phase.count (yes z) = 2^spare n := by
  have he := Fintype.card_congr (successful z)
  rw [Fintype.card_subtype] at he
  simpa only [Phase.count,accepting,BitString,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] using he.symm

theorem rejected (z : Label n) : Phase.count (no z) = 0 := by
  simp [Phase.count,accepting]

theorem born (z : Label n) : Phase.born (yes z) = 1 / 2^(n+1) := by
  rw [Phase.born_eq,accepted]
  have hc : Fintype.card (Address n) = 2^length n := by simp [Address,BitString]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat,length,pow_add]
  field_simp
  push_cast
  ring

theorem dark (z : Label n) : Phase.born (no z) = 0 := by
  rw [Phase.born_eq,rejected,Nat.cast_zero,zero_div]
end QGCT.Sight
