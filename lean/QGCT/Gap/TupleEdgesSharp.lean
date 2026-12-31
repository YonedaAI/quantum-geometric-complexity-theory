module

public import QGCT.Gap.TupleEdgesScale

/-!
# The sharp leading constant for ordinary decoder overhead

The ordinary minimum for the full minterm library is
2^k + floor(sqrt(2·2^k)) up to the displayed additive
errors. The upper bound also applies to any repeated-XOR
address construction and every batch size.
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


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


theorem shift (f : BooleanFunction n) (k : ℕ) :
    Bound (cells f k) {f} 1 (2^k + Nat.sqrt (2*2^k) + error k + 4*k) := by
  intro N
  have hi : cells f k ⊆ (fun h => h ∘ channel f k) '' library k := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,Set.mem_range_self w,rfl⟩
  apply ((Lift.batch_mono hi N).trans (Voting.batch_substitution _ _ _)).trans
  apply (Nat.add_le_add (channel_bound f _ N) ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left N (library_cost k)))).trans_eq
  ring

theorem project (k : ℕ) :
    Bound (cells (fun _ : BitString 0 => false) k) (library k) 1 0 := by
  intro N
  let ρ := fun z : BitString (0+k) => z ∘ Fin.natAdd 0
  have hi : cells (fun _ : BitString 0 => false) k ⊆ (fun h => h ∘ ρ) '' library k := by
    rintro _ ⟨w,rfl⟩
    refine ⟨_,Set.mem_range_self w,?_⟩
    funext x
    change decide (ρ x=w) = decide (channel (fun _ : BitString 0 => false) k x = w)
    have he : channel (fun _ : BitString 0 => false) k x = ρ x := by
      funext i
      change (ρ x i ^^ false) = ρ x i
      simp
    rw [he]
  apply ((Lift.batch_mono hi N).trans (Voting.batch_substitution _ _ _)).trans
  rw [batch_inputs (projections (Fin.natAdd 0)),zero_add,one_mul,mul_zero,add_zero]

theorem lower (hk : 2 ≤ k) :
    2^k + Nat.sqrt (2*2^k) ≤ poolCost (library k) + k := by
  have hu := (project k).cost
  rw [one_mul,add_zero] at hu
  exact ((regular (fun _ : BitString 0 => false) hk).cost_root hk).trans
    (Nat.add_le_add_right hu _)

theorem sharp (hk : 2 ≤ k) :
    2^k + Nat.sqrt (2*2^k) ≤ poolCost (library k) + k ∧
      poolCost (library k) ≤ 2^k + Nat.sqrt (2*2^k) + 254*4^(k/6) :=
  ⟨lower hk,library_cost _⟩

theorem cube (k : ℕ) : (4^(k/6))^3 ≤ (2:ℕ)^k := by
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Edges

end Cells

end QGCT.Gap.Tuple