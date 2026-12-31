module

public import QGCT.Masking.NoiseCover

/-!
# Correcting a translated table at both resource measures

An explicit list of exceptional assignments gives a circuit for the
exception indicator. Substituting its output and the translated input
function into XOR costs four additional gates under either measure.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments QGCT.Voting QGCT.Batch
open Cslib.Circuits.Boolean (interpretation)

namespace Noise

variable {n : ℕ}

theorem combine_price (f g : BooleanFunction n) :
    maximumPrice {combine f g} ≤ maximumPrice {f} + maximumPrice {g} + 4 := by
  let u : Fin 2 → BooleanFunction n := ![f,g]
  let φ : BitString n → BitString 2 := fun x i => u i x
  let op : BooleanFunction 2 := fun x => x 0 ^^ x 1
  have hh : size op ≤ 4 :=
    ((Synthesis.of_mem (s := inputs 2) ⟨0,rfl⟩).xor (Synthesis.of_mem ⟨1,rfl⟩)).complexity_le
  apply (maximum_singleton φ op).trans
  apply add_le_add
  · change maximumPrice (Set.range u) ≤ _
    simpa [Fin.sum_univ_two,u] using maximum_range u
  exact (maximum_complexity op).trans (by exact_mod_cast hh)

theorem edits_price (f g : BooleanFunction n) :
    maximumPrice {f} ≤ maximumPrice {g} + (edits f g * (2*n+2) + 10 : ℕ) := by
  let u := combine f g
  have he : combine g u = f := by funext; simp [combine,u,Bool.xor_left_comm]
  have he' : edits u (emptyTable n) = edits f g := by
    rw [← weight_combine,show combine u (emptyTable n) = u by funext;simp [combine,emptyTable],
      weight_combine]
  have hs : size (emptyTable n) ≤ 1 := (Synthesis.const (s := inputs n) false).complexity_le
  have hc := edits_cost u (emptyTable n)
  rw [he'] at hc
  have hu : maximumPrice {u} ≤ (↑(edits f g * (2*n+2) + 6 : ℕ) : ℝ) :=
    (maximum_complexity u).trans (Nat.cast_le.mpr (by change size u ≤ _;omega))
  have hh := combine_price g u
  rw [he] at hh
  push_cast at hu ⊢
  linarith

theorem aligned_cost (f g : BooleanFunction n) (a : BitString n) :
    size f ≤ size g + n + edits f (translates g a) * (2*n+2) + 5 ∧
    batchSize f ≤ batchSize g + n + edits f (translates g a) * (2*n+2) + 10 := by
  have hs : size (translates g a) ≤ size g + n :=
    (complexity_comp_le (I := interpretation) (shift a) (single g)).trans
      ((Nat.add_le_add_right (shift_size a) _).trans_eq (Nat.add_comm _ _))
  refine ⟨(edits_cost f _).trans (by gcongr),Nat.ceil_le.mpr ?_⟩
  have hp : maximumPrice {translates g a} ≤ (batchSize g:ℝ) + n := by
    apply (maximum_singleton (shift a) g).trans
    rw [add_comm (batchSize g:ℝ)]
    exact add_le_add ((maximum_cost _).trans (Nat.cast_le.mpr (shift_coordinates a))) (Nat.le_ceil _)
  apply (edits_price f (translates g a)).trans
  push_cast
  linarith

end Noise

end QGCT.Masking
