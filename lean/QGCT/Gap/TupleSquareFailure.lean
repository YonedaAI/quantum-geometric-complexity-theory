module

public import QGCT.Gap.TupleSquareUniform

/-!
# A fixed narrow partition witnesses every sufficiently large batch

For each desired violation choose one partition. All late
batch sizes witness the same violation without changing
either the partition or its labels. The witness statements
use only actual finite helper runs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


namespace Excess

variable {j L t : ℕ}


open Filter

def Fails (V : Table (n+4*d) (4*d)) (b : ℕ) : Prop :=
  ∀ᶠ N in atTop, ∃ c, Test V N c ∧
    ∀ a, Terminal.Helpers (Set.range V) (Set.range V) 1 a → b*c < N*a

theorem fails (hd : 5 ≤ d) {V : Table (n+4*d) (4*d)} (h : Window V)
    (hh : area d + 5*b*width d < poolCost (Set.range V)) : Fails V b := by
  filter_upwards [eventually_test hd h,eventually_gt_atTop 0] with N hN hp
  obtain ⟨c,hc⟩ := hN
  refine ⟨c,hc,fun a ha => ?_⟩
  have hm := ha.lower
  rw [batchCost_one,one_mul,h.regular.card,← area_eq] at hm
  have hu : 5*b*width d < a := by omega
  apply (Nat.mul_le_mul_left b hc.2.2.2.2).trans_lt
  rw [show b*(5*N*width d) = N*(5*b*width d) by ring]
  exact Nat.mul_lt_mul_of_pos_left hu hp

theorem Fails.reject {V : Table (n+4*d) (4*d)} (h : Fails V b) (hd : 5 ≤ d) (hu : d ≤ n/2+5) :
    ¬ ∀ N, Compress n N b := by
  intro hc
  obtain ⟨N,c,ht,he⟩ := h.exists
  obtain ⟨a,ha,hh⟩ := hc N d hd hu V c ht
  exact (he a ha).not_ge hh

theorem late_constant_iff :
    ¬ Constant ↔ ∀ b, ∃ n d, 5 ≤ d ∧ d ≤ n/2+5 ∧
      ∃ V : Table (n+4*d) (4*d), Fails V b := by
  constructor
  · intro h b
    obtain ⟨n,d,hd,hu,V,hV,hh⟩ := unbounded_iff.mp h (5*b)
    exact ⟨n,d,hd,hu,V,fails hd hV hh⟩
  intro h hc
  obtain ⟨b,hb⟩ := finite_constant_iff.mp hc
  obtain ⟨n,d,hd,hu,V,hV⟩ := h b
  exact hV.reject hd hu (hb n)

theorem late_polynomial_iff :
    ¬ PolynomialDistortion ↔ ∀ e m, ∃ n ≥ m, ∃ d, 5 ≤ d ∧ d ≤ n/2+5 ∧
      ∃ V : Table (n+4*d) (4*d), Fails V (n^e) := by
  constructor
  · intro h e m
    obtain ⟨n,hn,d,hd,hu,V,hV,hh⟩ := superpolynomial_iff.mp h (e+1) (max m 5)
    refine ⟨n,by omega,d,hd,hu,V,fails hd hV ?_⟩
    apply lt_of_le_of_lt _ hh
    rw [pow_succ,mul_comm 5]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _
  intro h hc
  obtain ⟨e,m,hb⟩ := finite_polynomial_iff.mp hc
  obtain ⟨n,hn,d,hd,hu,V,hV⟩ := h e m
  exact hV.reject hd hu (hb n hn)

end Excess

end Cells

end QGCT.Gap.Tuple