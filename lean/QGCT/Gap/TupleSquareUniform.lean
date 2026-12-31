module

public import QGCT.Gap.TupleSquareFinite

/-!
# One size suffices to witness all factors

For every data arity there is a threshold independent of
the desired loss. At any larger fixed batch size, compressing
cheap runs implies the scalar bound at that data arity.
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

theorem check_of_compress (hr : Ready n N) (h : Compress n N b) : Check n (5*b) := by
  intro d hd hu V hV
  obtain ⟨c,hc⟩ := hr.2 d hd hu V hV
  obtain ⟨a,ha,hh⟩ := h d hd hu _ c hc
  have hl := hh.trans (Nat.mul_le_mul_left b hc.2.2.2.2)
  rw [show b*(5*N*width d) = N*(5*b*width d) by ring] at hl
  have hi := Nat.le_of_mul_le_mul_left hl hr.1
  have hx := ha.lower
  rw [batchCost_one,one_mul,hV.regular.card,← area_eq] at hx
  omega

theorem uniform (n : ℕ) :
    ∃ K, 0 < K ∧ ∀ N ≥ K, ∀ b,
      (Scalar n b → Compress n N (2*b+12)) ∧
      (Compress n N b → Scalar n (rate (5*b))) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (all_ready n)
  exact ⟨K,(hK K le_rfl).1,fun N hN b => ⟨fun h => compress h N,
    fun h => backward (check_of_compress (hK _ hN) h)⟩⟩

theorem high_arity (hn : 14 ≤ n) (e : ℕ) : 2*n^e+12 ≤ n^(e+1) := by
  have : 1 ≤ n^e := Nat.pow_pos (by omega)
  rw [pow_succ]
  exact (show 2*n^e+12 ≤ n^e*14 by omega).trans (Nat.mul_le_mul_left _ hn)

theorem Compress.mono (h : Compress n N b) (hb : b ≤ m) : Compress n N m := by
  intro d hd hu V c hc
  obtain ⟨a,ha,hm⟩ := h d hd hu V c hc
  exact ⟨a,ha,hm.trans (Nat.mul_le_mul_right _ hb)⟩

theorem finite_constant_iff :
    Constant ↔ ∃ b, ∀ n N, Compress n N b := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,fun n N => compress (h n) N⟩
  rintro ⟨b,h⟩
  refine ⟨rate (5*b),fun n => ?_⟩
  obtain ⟨N,hN⟩ := (all_ready n).exists
  exact backward (check_of_compress hN (h n N))

theorem finite_polynomial_iff :
    PolynomialDistortion ↔ ∃ e m, ∀ n ≥ m, ∀ N, Compress n N (n^e) := by
  constructor
  · intro h
    obtain ⟨e,m,he⟩ := polynomial_iff_eventual.mp h
    exact ⟨e+1,max m 14,fun n hn N =>
      (compress (he n (by omega)) N).mono (high_arity (by omega) e)⟩
  rintro ⟨e,m,h⟩
  apply polynomial_iff.mpr
  refine ⟨e+1,max m 5,fun n hn => ?_⟩
  obtain ⟨N,hN⟩ := (all_ready n).exists
  apply (check_of_compress hN (h n (by omega) N)).mono
  rw [pow_succ,mul_comm 5]
  exact Nat.mul_le_mul_left _ (by omega)

end Excess

end Cells

end QGCT.Gap.Tuple