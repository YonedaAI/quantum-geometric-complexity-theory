module

public import QGCT.Masking.QueryFusionMass
public import QGCT.Masking.QuerySparseCircuit

/-!
# Finite costs at variable order

The reconstruction budget depends on input width, reference cost and
2^(n/(1+t)), where 2t is any available usable order. This control works
even when the order grows too slowly to preserve polynomial size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

def PairBound (f g : BooleanFunction n) (x y : ℕ) :=
  (size g ≤ x → size f ≤ y) ∧ (batchSize g ≤ x → batchSize f ≤ y) ∧
  (size f ≤ x → size g ≤ y) ∧ (batchSize f ≤ x → batchSize g ≤ y)

theorem PairBound.weaken (h : PairBound f g x y) (hy : y ≤ s) : PairBound f g x s :=
  ⟨fun hx => (h.1 hx).trans hy,fun hx => (h.2.1 hx).trans hy,
    fun hx => (h.2.2.1 hx).trans hy,fun hx => (h.2.2.2 hx).trans hy⟩

def Transfer (α : ℝ) (U : ℕ → Set ℕ) (M : Magnitude.Tests) :=
  ∀ r : ℕ, ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop,
    ∀ t, 2*t ∈ U n → ∀ x, n ≤ x → 2^(n/(t+1)) ≤ x →
      ∀ f g, Tree (width α n) r g → M n f g → PairBound f g x (B x)

def ceiling (x p : ℕ) := (x*2)^p

theorem ceiling_two (hx : 2^(n/(t+1)) ≤ x) (hp : 0 < p) : 2 ≤ ceiling x p := by
  have hu : 0 < x := lt_of_lt_of_le (by positivity) hx
  exact (Nat.le_mul_of_pos_left 2 hu).trans (Nat.le_self_pow hp.ne' _)

theorem ceiling_exp (hx : 2^(n/(t+1)) ≤ x) (ht : t+1 ≤ p) : 2^(n+1) ≤ ceiling x p := by
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 hx) p)
  rw [← pow_succ,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ n (Nat.succ_pos _)).trans_le (Nat.mul_le_mul_right _ ht)

theorem ceiling_resolves (hx : 2^(n/(t+1)) ≤ x) (hm : m ≤ n)
    (hp : 0 < p) (ht : p ≤ t) : Resolves m (ceiling x p) (t/p) := by
  unfold Resolves ceiling
  rw [← pow_mul]
  apply (Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ hm)).trans
  apply ceiling_exp hx
  rw [mul_left_comm]
  have hu := Nat.lt_mul_div_succ t hp
  rw [Nat.mul_succ] at hu
  have hv : p ≤ p*(t/p) := Nat.le_mul_of_pos_right _ (Nat.div_pos ht hp)
  omega

def tableBound (x p : ℕ) := ceiling x p*(4*x+2*2^1+1*(2^1+1)) + ceiling x p + 1

theorem tableBound_poly (p : ℕ) : PolynomiallyBounded (fun x => tableBound x p) := by
  unfold tableBound ceiling
  fun_prop

theorem truth_table (hn : n ≤ x) (hx : 2^n ≤ ceiling x p) :
    size f ≤ tableBound x p := by
  have hc : #(univ : Finset (BitString n)) = 2^n := by simp [BitString]
  apply (Sparse.sparse (m := 2^n) (d := 1) (S := univ) (f := f)
    (by rw [hc,mul_one]) (by simp)).trans
  rw [hc]
  unfold tableBound
  gcongr

theorem small_order (hn : n ≤ x) (hx : 2^(n/(t+1)) ≤ x) (ht : t < p) :
    PairBound f g x (tableBound x p) := by
  have hh (u : BooleanFunction n) : size u ≤ tableBound x p :=
    truth_table hn ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _)).trans
      (ceiling_exp hx ht))
  have hu (u : BooleanFunction n) : batchSize u ≤ size u :=
    Nat.ceil_le.mpr (maximum_complexity _)
  exact ⟨fun _ => hh _,fun _ => (hu f).trans (hh f),fun _ => hh _,fun _ => (hu g).trans (hh g)⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
