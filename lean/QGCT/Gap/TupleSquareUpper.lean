module

public import QGCT.Gap.TupleSquareSplit

/-!
# An upper bound within a fourth root of the two half libraries

At address length k each half library costs the size of the
half plus charges for its two quarter libraries.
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


namespace Library

variable {r s a b : ℕ}


theorem halves (k : ℕ) : Can k (2^k + 6 * 2^((k+1)/2)) := by
  have he : k/2 + (k+1)/2 = k := by omega
  have hh := @Can.split (k/2) ((k+1)/2) _ _ (linear _) (linear _)
  rw [he] at hh
  apply Can.mono hh
  have : 2^(k/2) ≤ 2^((k+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def edges (k : ℕ) := 2^(k/2) + 2^((k+1)/2) + 12*2^((k+3)/4)

theorem quarters (k : ℕ) : Can k (2^k + edges k) := by
  have he : k/2 + (k+1)/2 = k := by omega
  have hh := @Can.split (k/2) ((k+1)/2) _ _ (halves _) (halves _)
  rw [he] at hh
  apply Can.mono hh
  unfold edges
  have : 2^((k/2+1)/2) ≤ 2^((k+3)/4) := Nat.pow_le_pow_right (by decide) (by omega)
  have : 2^(((k+1)/2+1)/2) ≤ 2^((k+3)/4) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def extra (k : ℕ) := 4*k + edges k

theorem build (k : ℕ) :
    Synthesis interpretation (inputs k) (library k) (2^k + edges k) :=
  quarters k (fun i x => x i) (fun _ => ⟨_,rfl⟩)

theorem upper (f : BooleanFunction n) (k : ℕ) :
    Bound (cells f k) {f} 1 (2^k+extra k) := by
  intro N
  have hi : cells f k ⊆ (fun h => h ∘ channel f k) '' library k := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,Set.mem_range_self w,rfl⟩
  apply ((Lift.batch_mono hi N).trans (Voting.batch_substitution _ _ _)).trans
  apply (Nat.add_le_add (channel_bound f _ N) ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left N (cost_from_inputs (build k))))).trans_eq
  unfold extra
  ring

end Library

end Cells

end QGCT.Gap.Tuple