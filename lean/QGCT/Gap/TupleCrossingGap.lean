module

public import QGCT.Gap.TupleCrossingNumbers

/-!
# A uniform two-copy saving for the full minterm library

For every k≥100 the exchange cost for two copies uses at most
99 percent of the ordinary helper cost per copy after the
mandatory outputs. The additive gap grows like the square
root of the number of labels.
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


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


theorem two_copy (hk : 100 ≤ k) :
    100*batchCost (library k) 2 ≤ 198*poolCost (library k) + 2*2^k := by
  let d := (k-20)/4
  let g := k-4*d
  have hd : 20 ≤ d := by unfold d; omega
  have hl : 20 ≤ g := by unfold g d; omega
  have hu : g ≤ 23 := by unfold g d; omega
  have he : arity g d = k := by unfold arity g d; omega
  exact he ▸ difference hd hl hu

theorem price (hk : 100 ≤ k) :
    100*maximumPrice (library k) ≤ 99*(poolCost (library k):ℝ) + 2^k := by
  obtain ⟨C,hC⟩ := bounded_overhead (library k)
  have hh := (hC 2).1
  rw [Nat.cast_ofNat] at hh
  have hm : 100*(batchCost (library k) 2:ℝ) ≤ 198*poolCost (library k) + 2*(2:ℝ)^k := by
    exact_mod_cast two_copy hk
  linarith

theorem growing (hk : 100 ≤ k) :
    100*maximumPrice (library k) + Nat.sqrt (2*2^k) ≤
      100*(poolCost (library k):ℝ) + k := by
  have hl : (2:ℝ)^k + Nat.sqrt (2*2^k) ≤ poolCost (library k) + (k:ℝ) := by
    exact_mod_cast Edges.lower (k:=k) (by omega)
  linarith [price hk]

theorem lower (hk : 2 ≤ k) :
    4*2^k + 2*(Nat.sqrt (2*2^k):ℝ) ≤ 4*(maximumPrice (library k) + k) + 1 := by
  have hh := (Edges.project k).price
  rw [Nat.cast_one,one_mul,Nat.cast_zero,add_zero] at hh
  have hm := (regular (fun _ : BitString 0 => false) hk).price_root hk
  unfold cells at hh
  linarith

theorem strict (hk : 100 ≤ k) : maximumPrice (library k) < poolCost (library k) := by
  have hh : k < Nat.sqrt (2*2^k) := by
    apply Nat.le_sqrt.mpr
    have hm := quadratic (show 4 ≤ k+1 by omega)
    rwa [← sq,← pow_succ']
  have hu : (k:ℝ) < Nat.sqrt (2*2^k) := by exact_mod_cast hh
  linarith [growing hk]

end Crossing

end Cells

end QGCT.Gap.Tuple