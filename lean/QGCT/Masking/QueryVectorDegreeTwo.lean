module

public import QGCT.Masking.QueryVectorRankBenchmark

/-!
# A sequence of order-two subgroups with unbounded index
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open FiniteField QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped Topology

namespace Fiber

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

def orderTwo (d : ℕ) : Subgroup (Gal(Extension K p ((d+1)*2) / K)) :=
  Subgroup.zpowers (frob K p ((d+1)*2) ^ (d+1))

theorem orderTwo_card (d : ℕ) : Nat.card (orderTwo K p d) = 2 := by
  rw [orderTwo,Nat.card_zpowers,orderOf_pow,frob_order,
    Nat.gcd_eq_right (dvd_mul_right ..),Nat.mul_div_cancel_left _ (by omega)]

theorem orderTwo_index (d : ℕ) : (orderTwo K p d).index = d+1 := by
  have ht := index_mul_card K p ((d+1)*2) (orderTwo K p d)
  rw [orderTwo_card] at ht
  omega

theorem orderTwo_even (d : ℕ) : 2 ∣ Nat.card (orderTwo K p d) := by rw [orderTwo_card]

def chain (q : Mode) (k : ℕ) (f g : BooleanFunction n) (d : ℕ) :=
  benchmark (orderTwo_even K p d) (Fintype.equivFin _) q k f g

def normalized (q : Mode) (k : ℕ) (f g : BooleanFunction n) (d : ℕ) : ℝ :=
  (sInf (chain K p q k f g d) : ℕ) / ((2:ℝ)^n)^(d+1)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
