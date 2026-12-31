module

public import QGCT.Gap.LiftPost

/-!
# A shared decoder for any number of simultaneous outputs

The address has d bits. Computing its negations once costs d gates.
Every internal node of the binary decision tree costs three more.
The wires supplied to the decoder can repeat and may include inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


abbrev Table (n d : ℕ) := BitString d → BooleanFunction n

def decode (a : Fin d → BooleanFunction n) (v : Table n d) : BooleanFunction n :=
  fun x => v (fun i => a i x) x

def fee (d : ℕ) := d + 3 * (2^d - 1)

theorem fee_le (d : ℕ) : fee d ≤ 4 * (2^d - 1) := by
  have := Nat.lt_two_pow_self (n := d)
  unfold fee
  omega

theorem core (a : Fin d → BooleanFunction n) (v : Table n d)
    (ha : ∀ i, a i ∈ S) (hn : ∀ i, (fun x => !(a i x)) ∈ S)
    (hv : ∀ y, v y ∈ S) :
    Synthesis interpretation S {decode a v} (3 * (2^d - 1)) := by
  induction d with
  | zero =>
    have he : decode a v = v (fun _ => false) := by
      funext x
      have h : (fun i => a i x) = (fun _ => false) := funext fun i => Fin.elim0 i
      simp [decode,h]
    rw [he]
    exact Synthesis.of_mem (hv _)
  | succ d ih =>
    let row (c : Bool) := fun y : BitString d => v (Fin.cons c y)
    have h c := ih (Fin.tail a) (row c) (fun i => ha i.succ) (fun i => hn i.succ)
      (fun _ => hv _)
    have he : decode a v = (fun x =>
        (a 0 x && decode (Fin.tail a) (row true) x) ||
        (!a 0 x && decode (Fin.tail a) (row false) x)) := by
      funext x
      have hg : (fun i => a i x) = Fin.cons (a 0 x) (fun i => Fin.tail a i x) := by
        funext i
        cases i using Fin.cases <;> simp [Fin.tail]
      unfold decode
      rw [hg]
      cases a 0 x <;> simp [row]
    rw [he]
    have hp := ((Synthesis.of_mem (ha 0)).and (h true)).or
      ((Synthesis.of_mem (hn 0)).and (h false))
    apply hp.mono Set.Subset.rfl Set.Subset.rfl
    have : 0 < 2^d := by positivity
    rw [pow_succ]
    omega

theorem tree (a : Fin d → BooleanFunction n) (v : Table n d)
    (ha : ∀ i, a i ∈ S) (hv : ∀ y, v y ∈ S) :
    Synthesis interpretation S {decode a v} (fee d) := by
  let neg := fun i x => !(a i x)
  have hn : Synthesis interpretation S (Set.range neg) d := by
    simpa using Synthesis.family neg (fun _ => 1) (fun i => (Synthesis.of_mem (ha i)).not)
  exact hn.trans (core a v (fun i => Or.inl (ha i)) (fun i => Or.inr ⟨i,rfl⟩)
    (fun y => Or.inl (hv y)))

end QGCT.Gap.Tuple
