module

public import QGCT.Quantum.NonlinearCharge

/-!
# Arbitrary erasures of distinct genuinely nonlinear gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo
open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}


variable {T : Test f J} {u : Wire n C.size}

variable {H : Finset (Fin C.size)} {B : Type} {θ : (J → Bool) → B}

def bits (k A : ℕ) := tax (600*(k+1)) (5*(1+3*A))
def radius (k A : ℕ) := reach (600*(k+1)) (5*(1+3*A))

theorem erased {k A : ℕ}
    (hc : C.Computes interpretation (single f)) (hp : Clean T)
    (ha : T.Far C S r) (hs : n ≤ 44*S.card) (hg : C.size ≤ A*n)
    (hr : radius k A ≤ r) (hh : bits k A*(5*H.card) ≤ n) :
    k*(n*volume J) ≤ charge T C H := by
  let θ := fun x (g : ↥H) => legend (T.signal C g.val) x
  have hd : Known T C H θ := fun x y e g h => congrFun e ⟨g,h⟩
  have he : Fintype.card (↥H → Symbol) ≤ 2^(5*H.card) := by
    rw [Fintype.card_fun,Fintype.card_coe,pow_mul]
    exact Nat.pow_le_pow_left card_symbol _
  exact load hc hp ha hs hg hr hd he hh

def high (T : Test f J) (C : Circuit signature n 1) (d : ℕ) :=
  (genuine T C).filter fun g => d*volume J < weight (T.signal C g)

lemma high_bound (T : Test f J) (C : Circuit signature n 1) (d : ℕ) :
    charge T C (high T C d) ≤ C.size*(d*volume J) := by
  let s := genuine T C \ high T C d
  have ht : s.card ≤ C.size := by simpa using card_le_univ s
  calc
    _ ≤ ∑ _g ∈ s, d*volume J := by
      apply sum_le_sum
      intro g hg
      exact le_of_not_gt fun h =>
        (mem_sdiff.mp hg).2 (mem_filter.mpr ⟨(mem_sdiff.mp hg).1,h⟩)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ht

lemma high_lt {A : ℕ} (T : Test f J) (C : Circuit signature n 1) (d : ℕ)
    (hg : C.size ≤ A*n) (hn : 0 < n) :
    charge T C (high T C d) < (A*d+1)*(n*volume J) := by
  have hv := volume_pos J
  apply lt_of_le_of_lt ((high_bound T C d).trans (Nat.mul_le_mul_right _ hg))
  linarith only [Nat.mul_pos hn hv]


end QGCT.Quantum.Nonlinear
