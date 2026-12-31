module

public import QGCT.Gap.TupleBundlePool

/-!
# A grouped readout

The selector for each old column is the OR of all its
label-enable pairs. A choice of representatives recovers the
old address while fixing all other label bits.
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


variable {ρ : Fin d → Fin k} {X : BitString (n+k+(k+1))}

def enable (n : ℕ) (i : Fin k) : BooleanFunction (n+k+(k+1)) :=
  fun x => x ((Fin.natAdd n i).castAdd (k+1))

def label (n : ℕ) (i : Fin k) : BooleanFunction (n+k+(k+1)) :=
  fun x => x (Fin.natAdd (n+k) i.succ)

def tag (n : ℕ) (i : Fin k) := meetBit (label n i) (enable n i)

def fiber (π : Fin k → Fin d) (a : Fin d) := univ.filter fun i => π i = a

@[simp] theorem mem_fiber : i ∈ fiber π l ↔ π i = l := by simp [fiber]

def bucket (n : ℕ) (I : Finset (Fin k)) : BooleanFunction (n+k+(k+1)) :=
  fun x => decide (∃ i ∈ I, tag n i x = true)

def codes (n : ℕ) (π : Fin k → Fin d) (X : BitString (n+k+(k+1))) : BitString (d+1) :=
  Fin.cons (X (Fin.natAdd (n+k) 0)) (fun l => bucket n (fiber π l) X)

def read (n : ℕ) (π : Fin k → Fin d) (X : BitString (n+k+(k+1))) : BitString (n+(d+1)) :=
  pin n (codes n π X) (trim n k (trim (n+k) (k+1) X))

theorem factor (v : Fin d → BooleanFunction n) (π : Fin k → Fin d) :
    mux v ∘ read n π = mux (guard v π) := by
  funext x
  rw [Function.comp_apply,read,Indicator.evaluate]
  apply Bool.eq_iff_iff.mpr
  simp [mux,Indicator.part,codes,bucket,tag,label,enable,guard,key,meetBit,trim]
  aesop

def mask (π : Fin k → Fin d) (ρ : Fin d → Fin k) (w : BitString (d+1)) : BitString (k+1) :=
  Fin.cons (w 0) fun i => if ρ (π i) = i then w (π i).succ else false

def project (n : ℕ) (π : Fin k → Fin d) (ρ : Fin d → Fin k) (x : BitString (n+(d+1))) :
    BitString (n+k+(k+1)) :=
  pin (n+k) (mask π ρ (x ∘ Fin.natAdd n)) (feed n k (trim n (d+1) x))

theorem codes_restore (hρ : Function.RightInverse ρ π) (x : BitString (n+(d+1))) :
    codes n π (project n π ρ x) = x ∘ Fin.natAdd n := by
  funext j
  cases j using Fin.cases with
  | zero => simp [codes,project,pin,mask]
  | succ j =>
    apply Bool.eq_iff_iff.mpr
    simp [codes,bucket,tag,label,enable,meetBit,project,pin,feed,mask]
    constructor
    · rintro ⟨i,hi,_,hx⟩
      rwa [hi] at hx
    intro hx
    exact ⟨ρ j,hρ j,by rw [hρ j],by rw [hρ j]; exact hx⟩

theorem restore (n : ℕ) (hρ : Function.RightInverse ρ π) :
    Function.LeftInverse (read n π) (project n π ρ) := by
  intro x
  rw [read,codes_restore hρ]
  funext j
  cases j using Fin.addCases with
  | left j => simp [pin,trim,project,feed]
  | right j => simp [pin]

end Bundle

end QGCT.Gap.Tuple