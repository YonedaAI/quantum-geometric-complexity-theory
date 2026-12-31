module

public import QGCT.Consistency.Cloud

/-!
# A quadratic versus exponential tradeoff at every large length

The number of independent tags is exponential in input length
divided by binary width. The same tag family works for all
full-input one-bit preprocessors, including nonuniform choices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

variable {t : ℕ}

def quota (m : ℕ) := m/(32*(m.size+5))

theorem large (hm : 2304 ≤ m) : 128*(m.size+5) ≤ m := by
  by_cases hs : m.size ≤ 13
  · omega
  have hp : ∀ i : ℕ, 13 ≤ i → 128*(i+6) ≤ 2^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have hu := (hp (m.size-1) (by omega)).trans (Nat.lt_size.mp (by omega : m.size-1 < m.size))
  rw [show m.size+5 = m.size-1+6 by omega]
  exact hu

theorem budget (m : ℕ) : 4*extent (quota m) ≤ m := by
  have hs : (quota m).size ≤ m.size := Nat.size_le.mpr
    ((Nat.div_le_self _ _).trans_lt (Nat.size_le.mp le_rfl))
  calc
    _ = quota m*(4*(8*(quota m).size+35)) := by unfold extent; ring
    _ ≤ quota m*(32*(m.size+5)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem room (hm : 2304 ≤ m) :
    1 ≤ quota m ∧ extent (quota m)+16*(quota m).size+331 ≤ m ∧
      m ≤ 2*(m-extent (quota m)-299) := by
  have hu := budget m
  have hv := large hm
  have hs : (quota m).size ≤ m.size := Nat.size_le.mpr
    ((Nat.div_le_self _ _).trans_lt (Nat.size_le.mp le_rfl))
  exact ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 32*(m.size+5))).mpr (by omega),
    by omega,by omega⟩

theorem dense (hm : 2304 ≤ m) (hb : 128*b < m^2) :
    32*b < (m-extent (quota m)-299)^2 := by
  have hh := (room hm).2.2
  have hs := Nat.pow_le_pow_left hh 2
  rw [mul_pow] at hs
  omega

theorem full_cloud (hm : 2304 ≤ m) (hb : 128*price {w | f w = true} m < m^2) :
    Nonempty (Relay.Cloud f m (2^(quota m-1))) :=
  cloud (room hm).1 (room hm).2.1 (dense hm hb)

theorem full_price (hm : 2304 ≤ m) (ha : AssistedAt f m t) :
    m^2 ≤ 128*price {w | f w = true} m ∨ 2^(quota m-1) ≤ 36*t^2 := by
  rcases tradeoff (room hm).1 (room hm).2.1 ha with h|h
  · exact Or.inl (le_of_not_gt fun hb => h.not_gt (dense hm hb))
  exact Or.inr h

theorem full_input [Finite Q] (H : Computes M f m T S)
    (hm : 2304 ≤ m) (ha : AssistedAt f m t) :
    m^2 ≤ 128*(costBits k Q T S*T) ∨ 2^(quota m-1) ≤ 36*t^2 := by
  rcases preprocessing H (room hm).1 (room hm).2.1 ha with h|h
  · exact Or.inl (le_of_not_gt fun hb => h.not_gt (dense hm hb))
  exact Or.inr h


end Locks

end QGCT.Consistency
