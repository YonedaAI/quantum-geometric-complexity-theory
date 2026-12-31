module

public import QGCT.Secret.Scheme
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Parity of designated source bits

Flipping one designated bit is an involutive permutation.
It changes the parity even when the source has additional
unused coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


def toggle (i : Fin n) : Equiv.Perm (BitString n) where
  toFun x k := if k = i then !(x k) else x k
  invFun x k := if k = i then !(x k) else x k
  left_inv x := by funext k; by_cases h : k = i <;> simp [h]
  right_inv x := by funext k; by_cases h : k = i <;> simp [h]

@[simp] theorem toggle_self (i : Fin n) (x : BitString n) : toggle i x i = !(x i) := by
  simp [toggle]

theorem toggle_ne {k i : Fin n} (h : k ≠ i) (x : BitString n) : toggle i x k = x k := by
  simp [toggle,h]

variable [Fintype ι]

def parity (p : ι ↪ Fin n) (x : BitString n) := decide ((∑ i, (x (p i)).toNat) % 2 = 1)

theorem parity_toggle (p : ι ↪ Fin n) (i : ι) (x : BitString n) :
    parity p (toggle (p i) x) = !(parity p x) := by
  have hh : (∑ k ∈ univ.erase i, (toggle (p i) x (p k)).toNat) =
      ∑ k ∈ univ.erase i, (x (p k)).toNat := by
    apply sum_congr rfl
    intro k hk
    rw [toggle_ne (p.injective.ne (mem_erase.mp hk).1)]
  unfold parity
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun i => (x (p i)).toNat) (mem_univ i),
    hh,toggle_self]
  apply Bool.eq_iff_iff.mpr
  cases x (p i) <;> simp <;> omega

end QGCT.Secret