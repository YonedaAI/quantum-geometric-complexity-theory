module

public import QGCT.Gap.TupleBundlePrep

/-!
# The one allowed mixed wire

The common old value gates the OR of all enabled labels.
Each nonconstant section of the final readout is already
visible on this one wire.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


namespace Single

open Probe

variable {f : BooleanFunction n}
  {U : Pool (n+k+(k+1))} {I : Finset (Fin k)} {g : ℕ}


def combined (f : BooleanFunction n) (k : ℕ) :=
  meetBit (bucket n (univ : Finset (Fin k))) (lift k (f ∘ trim n k))

theorem combined_zero (f : BooleanFunction n) (k : ℕ) :
    combined f k ∘ pin (n+k) (blank k) = fun _ => false := by
  funext x
  simp [combined,bucket,tag,label,meetBit,pin,blank]

theorem combined_mark (f : BooleanFunction n) (i : Fin k) :
    combined f k ∘ pin (n+k) (mark i.succ) = fan f k i := by
  have he := bucket_mark n univ i
  rw [ite_eq_left (mem_univ _)] at he
  funext x
  change ((bucket n univ ∘ pin (n+k) (mark i.succ)) x &&
    (lift k (f ∘ trim n k) ∘ pin (n+k) (mark i.succ)) x) = _
  rw [he,lift_pin]
  rfl

theorem final_unmixed (h : combined f k ∈ U) : ¬ Probe.Mixed U (mux (fan f k)) := by
  apply inherited
  intro i hl
  cases i using Fin.cases with
  | zero => exact (hl ⟨true,part_zero _ _⟩).elim
  | succ i =>
    refine ⟨_,h,(combined_mark _ _).trans (cofactor _ _).symm,?_⟩
    intro he
    exact hl ⟨false,(cofactor _ _).trans
      ((combined_mark _ _).symm.trans (he.trans (combined_zero _ _)))⟩

theorem final_gate (f : BooleanFunction n) (k : ℕ) :
    joinBit (fun x => x (Fin.natAdd (n+k) 0)) (combined f k) = mux (fan f k) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [joinBit,combined,mux,Indicator.part,bucket,tag,label,enable,meetBit,lift,data,fan,
    guard,key,trim,common]
  aesop

def Limited (z : BooleanFunction (n+k+(k+1))) (U : Pool (n+k+(k+1))) (g : ℕ) :=
  ∃ p : Program signature (n+k+(k+1)) g, U ⊆ available interpretation p ∧ sites p ⊆ {z}

theorem allowed (z : BooleanFunction (n+k+(k+1))) (h : Clean U g) : Limited z U g := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p,hp,hs ▸ Set.empty_subset _⟩

theorem Limited.extend {o : Op}
    {w : Fin (signature.Arity o) → BooleanFunction (n+k+(k+1))}
    {x z : BooleanFunction (n+k+(k+1))} (h : Limited z U g)
    (hw : ∀ i, w i ∈ U) (he : applyGate o w = x) (hz : Probe.Mixed U x → x = z) :
    Limited z (insert x U) (g+1) := by
  obtain ⟨p,hp,hc⟩ := h
  have hh (i) : ∃ a, p.wireFunction interpretation a = w i := hp (hw i)
  choose a ha using hh
  let l : Line signature (n+k+(k+1)) g := ⟨o,a⟩
  have hs : signal p l = x := (congrArg (applyGate o) (funext ha)).trans he
  refine ⟨p.gate l,?_,?_⟩
  · rw [← hs]
    exact (Set.insert_subset_insert hp).trans (retain p l)
  rw [sites,hs]
  split
  · next h => exact Set.insert_subset (hz (h.restrict hp)) hc
  exact hc

end Single

end Bundle

end QGCT.Gap.Tuple