module

public import QGCT.Catalog.Merge

/-!
# Controlling the loss when palettes are built in layers

Expanding two menus of width k to one of width 4k spends at most twice
the new width in total, including the histories of both children. It costs
at most eighteen bits of choice per new menu entry compared with using
the final width for every previous pair selection.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Palette

variable {S : Pool m}

/-- The induction estimates for one palette. -/
structure Rich (P : Palette S k) : Prop where
  small : P.cost ≤ 2 * k
  many : (k ^ 2) ^ P.cost ≤ P.choices * 2 ^ (18 * k)

variable {P Q : Palette S k}

theorem combine (hp : P.Rich) (hq : Q.Rich)
    (h : Disjoint P.region Q.region) {g : ℕ} (hg : 2 * g ≤ k^2) :
    (k ^ 2) ^ (P.merge Q g h).cost ≤ (P.merge Q g h).choices * 2 ^ (36*k + g) := by
  have hu : (k ^ 2) ^ (P.cost + Q.cost) ≤ P.choices * Q.choices * 2 ^ (36*k) := by
    rw [Nat.pow_add, show 36*k = 18*k + 18*k by omega, Nat.pow_add,
      Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hp.many hq.many
  rw [cost_merge, Nat.pow_add, Nat.pow_add _ (36 * k)]
  refine (Nat.mul_le_mul_right _ hu).trans ?_
  rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ (36 * k)), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (P.mix_count Q h g hg)

theorem expand (hp : P.Rich) (hq : Q.Rich) (h : Disjoint P.region Q.region)
    (hk : 8 ≤ k) : (P.merge Q (4*k) h).Rich := by
  have hg : 2 * (4*k) ≤ k ^ 2 := by
    rw [← Nat.mul_assoc,Nat.pow_two]
    exact Nat.mul_le_mul_right _ hk
  have hd : (P.merge Q (4*k) h).cost ≤ 2 * (4*k) := by
    rw [cost_merge]
    have := hp.small
    have := hq.small
    omega
  refine ⟨hd,?_⟩
  let R := P.merge Q (4*k) h
  change ((4*k)^2)^R.cost ≤ R.choices * 2^(18*(4*k))
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_comm ((4^2) ^ R.cost)]
  refine (Nat.mul_le_mul_right _ (combine hp hq h hg)).trans ?_
  rw [Nat.mul_assoc, show 4^2 = 2^4 by decide, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  change R.cost ≤ 2 * (4 * k) at hd
  omega

theorem initial_rich (f : Fin k → BooleanFunction m) (hs : ∀ i, f i ∈ S)
    (hf : Function.Injective f) : (initial f hs hf).Rich := by
  have hd : (initial f hs hf).cost = 0 := Fintype.card_empty
  have hn : (initial f hs hf).choices = 1 := Fintype.card_unit
  constructor
  · rw [hd]
    exact Nat.zero_le _
  rw [hd,hn,Nat.pow_zero,Nat.one_mul]
  exact Nat.pow_pos (by decide)

end Palette

end QGCT.Catalog
