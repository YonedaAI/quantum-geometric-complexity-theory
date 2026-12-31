module

public import QGCT.Consistency.Frame

/-!
# One transcript inequality for deterministic and nondeterministic reports

If the addresses on a diagonal set can be recovered from the
designated side bits and an input crossing transcript, the same
quadratic inequality applies regardless of how the runs were chosen.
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

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

abbrev Symbol (k : ℕ) (Q : Type) (T S : ℕ) :=
  CanonicalSnapshot k Q (min S (k*(T+1)))

structure Coding (k : ℕ) (Q : Type) (T S : ℕ) (R : Finset (Name d)) where
  label : Position d → ↥R → List (Symbol k Q T S)
  used : ↥R → ℕ
  identifies : ∀ a, Function.Injective (fun i : ↥R => (side a i.val,label a i))
  charges : ∀ i, (∑ a, (label a i).length) ≤ used i
  budget : ∀ i, used i ≤ T

variable [Finite Q] (H : Coding k Q T S R)
include H

theorem Coding.average (hh : 2^h ≤ R.card) :
    R.card * (8*(h*(h-1))) ≤ costBits k Q T S * ∑ i, H.used i := by
  let _ := Fintype.ofFinite Q
  have hu := card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  have hv := aggregate (height_bound hh)
    (show 2^h ≤ Fintype.card ↥R by simpa using hh) hu hb H.identifies
  rw [Fintype.card_coe] at hv
  exact hv.trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => H.charges i))

theorem Coding.product (hh : 2^h ≤ R.card) :
    8*(h*(h-1)) ≤ costBits k Q T S*T := by
  apply Nat.le_of_mul_le_mul_left _ ((Nat.two_pow_pos h).trans_le hh)
  refine (H.average hh).trans ?_
  calc
    _ ≤ costBits k Q T S * ∑ _ : ↥R, T :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => H.budget i))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]; ring


end Frame

end QGCT.Consistency
