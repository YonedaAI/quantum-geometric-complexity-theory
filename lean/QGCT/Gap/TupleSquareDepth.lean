module

public import QGCT.Gap.TupleSquareRecover

/-!
# Choosing a scale fitting both actual cost and price

Use t=2^d with d minimal subject to d≥5, P(f)≤t² and
2C(f)≤t³. A direct decoder bound gives d≤⌊n/2⌋+5
at every old arity.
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


theorem general (f : BooleanFunction n) : poolCost {f} ≤ 2 + 3*2^n := by
  let y : Bool → BooleanFunction n := fun b _ => b
  have hu : Synthesis interpretation (inputs n) (Set.range y) 2 := by
    simpa using Synthesis.family y (fun _ => 1) (fun b => Synthesis.const b)
  let u : Table n n := fun x => y (f x)
  have hi : Set.range u ⊆ Set.range y := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  have hh := readout_cost (uniform n) id id u
  have he : readout id id u = f := rfl
  rw [he,← Lift.cost_single] at hh
  exact hh.trans (Nat.add_le_add_right ((cost_mono hi).trans (cost_from_inputs hu)) _)

def Enough (f : BooleanFunction n) (d : ℕ) :=
  5 ≤ d ∧ units f ≤ width d ∧ 2*poolCost {f} ≤ volume d

theorem enough (f : BooleanFunction n) : Enough f (n/2+5) := by
  let d := n/2+5
  have hd : 5 ≤ d := by unfold d; omega
  have hs : 2*poolCost {f} ≤ width d := by
    have hh : 2^(n+4) ≤ 2^(d*2) := Nat.pow_le_pow_right (by decide) (by unfold d; omega)
    have hm := general f
    have : 0 < 2^n := by positivity
    rw [width,side,← pow_mul]
    rw [pow_add] at hh
    omega
  refine ⟨hd,?_,hs.trans ?_⟩
  · exact (Nat.ceil_le.mpr (Voting.maximum_cost _)).trans (by change poolCost {f} ≤ width d; omega)
  rw [width,volume]
  exact Nat.pow_le_pow_right (show 0 < side d from (by decide : 0 < 32).trans_le (wide hd))
    (by decide)

theorem exists_depth (f : BooleanFunction n) : ∃ d, Enough f d := ⟨_,enough f⟩

def selected (f : BooleanFunction n) := Nat.find (exists_depth f)

theorem selected_spec (f : BooleanFunction n) : Enough f (selected f) :=
  Nat.find_spec (exists_depth f)

theorem selected_le (f : BooleanFunction n) : selected f ≤ n/2+5 :=
  Nat.find_min' (exists_depth f) (enough f)

theorem selected_min (f : BooleanFunction n) (hd : d < selected f) : ¬ Enough f d :=
  Nat.find_min (exists_depth f) hd

end Excess

end Cells

end QGCT.Gap.Tuple