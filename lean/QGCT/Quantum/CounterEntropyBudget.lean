module

public import QGCT.Quantum.CounterEntropyRecover

/-!
# Pricing a pair of records that recover a coordinate block
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

variable [Fintype J]

variable {K R : Type} [Fintype K] [Fintype R]
    {θ : (J → Bool) → K} {φ : (J → Bool) → R}

def pair (a : Price θ h) (e : Price φ k) : Price (fun x => (θ x,φ x)) (h+k) where
  M := a.M*e.M
  pos := Nat.mul_pos a.pos e.pos
  w := fun t => a.w t.1 * e.w t.2
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul]
    exact Nat.mul_le_mul a.total e.total
  cost := by
    rw [mul_pow,add_mul,pow_add,prod_mul_distrib,mul_mul_mul_comm]
    exact Nat.mul_le_mul a.cost e.cost

lemma priced (a : Price θ h)
    (he : ∀ x y, θ x = θ y → (∀ i ∉ B, x i = y i) → x = y) : B.card ≤ h := by
  let u := fun x : J → Bool => fun i : ↥(Bᶜ) => x i
  have hc : ∀ x y, θ x = θ y → u x = u y → x = y := fun x y eq hu =>
    he x y eq fun i hi => congrFun hu ⟨i,mem_compl.mpr hi⟩
  have hp (x) (i) (hi : i ∈ B) (hn : u (Echo.flip x i) ≠ u x) : 1 ≤ 0 := by
    apply False.elim
    apply hn
    funext j
    exact flip_other _ (ne_of_mem_of_not_mem hi (mem_compl.mp j.property)).symm
  have hd := a.charge (S:=B) u hc (fun _ _ => 0) hp
  simp only [sum_const_zero,add_zero] at hd
  exact Nat.le_of_mul_le_mul_right hd (volume_pos J)


end QGCT.Quantum.CounterEntropy
