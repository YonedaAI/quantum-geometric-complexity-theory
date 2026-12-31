module

public import QGCT.Gap.TupleGuard

/-!
# An arbitrarily small relative overhead for typical tables

The relative cost of the extension and the number of additional
inputs both tend to zero relative to ordinary joint cost as the
two width conditions are strengthened. The extension includes
every old column as a restriction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


open PairTests.Isolation

variable {c : ℕ} {v : Table n d} {f : BooleanFunction m}

theorem Typical.nonconstant (h : Typical c f) : ¬ Static f := by
  rintro ⟨b,rfl⟩
  have hp := h.hard
  have hu : gates (fun _ : BitString m => b) ≤ 1 := (Synthesis.const b).complexity_le
  have hh := Nat.mul_le_mul_left m hu
  have := Nat.lt_two_pow_self (n:=m)
  omega

theorem Typical.shortage (h : Typical c f) (hv : Presents v f)
    (hd : c*d ≤ n) (hn : 4*c*m ≤ 2^n) :
    c^2 * Tuple.shortage (Set.range v) f (fee d) ≤ (3*c+1)*gates f := by
  have he := Nat.sub_add_cancel hv.cost
  unfold Tuple.shortage
  linarith only [h.near hv.1 hd v,Nat.mul_le_mul_left c (h.decoder hv.1 hn),
    congrArg (c^2 * ·) he]

theorem Typical.compare (h : Typical c f) (hv : Presents v f)
    (hd : c*d ≤ n) (hn : 4*c*m ≤ 2^n) (hc : 0 < c) :
    c*(c-1)*Tuple.shortage (Set.range v) f (fee d) ≤ (3*c+1)*poolCost (Set.range v) ∧
    (c-1)*fee d ≤ poolCost (Set.range v) := by
  have hu := (h.cost hv hd hn).1
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hc
    linarith only [Nat.mul_le_mul_left (c-1) (h.shortage hv hd hn),
      Nat.mul_le_mul_left (3*c+1) hu]
  apply Nat.le_of_mul_le_mul_left _ hc
  linarith only [hu,Nat.mul_le_mul_left (c-1) (h.decoder hv.1 hn)]

theorem Typical.overhead (h : Typical c f) (hv : Presents v f)
    (hd : c*d ≤ n) (hn : 4*c*m ≤ 2^n) (hc : 0 < c) :
    Extension (Set.range v) f (fee d) ∧
    c*(c-1)*gates (compensate (Set.range v) f (fee d)) ≤
      (c*(c-1)+97*c+32)*poolCost (Set.range v) ∧
    c*(c-1)*(7*(3*Tuple.shortage (Set.range v) f (fee d))) ≤
      (63*c+21)*poolCost (Set.range v) := by
  have he := hv.extension h.nonconstant
  obtain ⟨h₁,h₂⟩ := h.compare hv hd hn hc
  refine ⟨he,?_,?_⟩
  · rw [he.cost]
    linarith only [h₁,Nat.mul_le_mul_left c h₂]
  linarith only [h₁]

theorem all_savings (hc : 0 < c) :
    ∃ n₀, ∀ n ≥ n₀, ∀ d, c*d ≤ n → ∀ v : Table n d, v ∉ unusual c n d →
      Extension (Set.range v) (flatten v) (fee d) ∧
      c*(c-1)*gates (compensate (Set.range v) (flatten v) (fee d)) ≤
        (c*(c-1)+97*c+32)*poolCost (Set.range v) ∧
      c*(c-1)*(7*(3*shortage (Set.range v) (flatten v) (fee d))) ≤
        (63*c+21)*poolCost (Set.range v) := by
  obtain ⟨n₀,h⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_pow_le_pow (8*c) 1 (show 1 < 2 by decide))
  refine ⟨n₀,fun n hn d hd v hv => ?_⟩
  have hu : Typical c (flatten v) := by_contra hv
  apply hu.overhead (presents v) hd _ hc
  have hl := h n hn
  rw [pow_one] at hl
  have hh : d ≤ n := (Nat.le_mul_of_pos_left _ hc).trans hd
  linarith only [hl,Nat.mul_le_mul_left c hh]

end QGCT.Gap.Tuple
