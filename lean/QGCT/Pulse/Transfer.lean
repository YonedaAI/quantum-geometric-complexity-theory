module

public import QGCT.Pulse.Criterion
public import QGCT.Lacunary.Transfer

/-!
# The binary verifier and bounded gaps for synchronous pulse counts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion
open QGCT.Lacunary
namespace QGCT.Pulse

variable (s : Bool) {i : ℕ} {A : Set Word} {p : Law}

def through (v : QGCT.Uniform.Hilbert) (s : Bool) (i d : ℕ) :=
  Recurs (fun j : Fin d => observe v s i (j.val+1))

def recurrentBank (v : QGCT.Uniform.Hilbert) (s : Bool) (i : ℕ) :=
  ∀ d, through v s i d

theorem fields {ι : Type*} [Fintype ι] (hp : Universal p.vector) (hi : Decides i A)
    {d : ι → ℕ} (hd : Function.Injective d) (hx : ∀ j, d j + 1 ∈ band s i) :
    let t := fun j => observe p.vector s i (d j+1)
    Aperiodic (clockBank t) ∧ Recurs t := by
  intro t
  have ha : AlgebraicIndependent ℚ t :=
    (hp s hi).comp (fun j => ⟨d j,hx j⟩) (fun _ _ h => hd (congrArg Subtype.val h))
  have hl (j : ι) : 0 ≤ t j := (range_obs s i _ p).1
  have hu (j : ι) : t j ≤ 1 := (range_obs s i _ p).2.trans (by norm_num)
  exact ⟨advances hl hu ha,fun a _ h => joint hl hu ha a h⟩

theorem exact_level (hp : Universal p.vector) (hi : Decides i A) (d : ℕ) :
    through p.vector s i d ↔ d ∈ band s i := by
  constructor
  · intro h
    cases d with
    | zero => exact zero_mem _ _
    | succ d =>
      by_contra hd
      exact charged h ⟨d,by omega⟩ (silence s (d+1) hi p hd)
  intro hd
  exact (fields s hp hi (d := fun j : Fin d => j.val) Fin.val_injective
    (fun j => hi.initial hd j.isLt)).2

theorem bank_iff (hp : Universal p.vector) (hi : Decides i A) :
    recurrentBank p.vector s i ↔ ¬Easy s A := by
  rw [recurrentBank,hi.unbounded_iff]
  exact forall_congr' (exact_level s hp hi)

theorem binary :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      ∀ M, (P encBits ≠ NP encBits ↔ recurrentBank (tilted M).vector false i) ∧
      (recurrentBank (tilted M).vector false i ↔ Rich (tilted M).vector false i) ∧
      (recurrentBank (tilted M).vector false i ↔ Ensemble.NullIndependent (reading false i)) := by
  obtain ⟨C,i,hi,h⟩ := Lacunary.binary
  refine ⟨C,i,hi,fun M => ?_⟩
  obtain ⟨hp,he,hg⟩ := h M
  have hc := (bank_iff false hp hi).trans (rich_iff hp false hi).symm
  exact ⟨he.trans hc.symm,hc,hc.trans hg⟩

end QGCT.Pulse
