module

public import QGCT.Gap.TupleFlatten

/-!
# One block of a shared multiplexer

Every low address minterm is computed once and can be reused
at every high address. The final OR over a nonempty block
uses exactly one fewer gate than the number of leaves.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {r : ℕ}

def matchWord (a : Fin k → BooleanFunction n) (w : BitString k) : BooleanFunction n :=
  fun x => decide ((fun i => a i x) = w)

theorem match_gate (a : Fin k → BooleanFunction n) (w : BitString k)
    (ha : ∀ i, a i ∈ S) (hn : ∀ i, (fun x => !(a i x)) ∈ S) (hk : 0 < k) :
    Synthesis interpretation S {matchWord a w} (k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let v := (fun x => decide (a 0 x = w 0))
    have hv : v ∈ S := by
      cases h : w 0 with
      | false => simpa [v,h] using hn 0
      | true => simpa [v,h] using ha 0
    cases k with
    | zero =>
      have he : matchWord a w = v := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp [v,matchWord,funext_iff,Fin.forall_fin_succ]
      rw [he]
      exact Synthesis.of_mem hv
    | succ k =>
      have he : matchWord a w =
          fun x => v x && matchWord (Fin.tail a) (Fin.tail w) x := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp [v,matchWord,funext_iff,Fin.forall_fin_succ,Fin.tail]
      rw [he]
      exact ((Synthesis.of_mem hv).and (ih _ _ (fun i => ha i.succ) (fun i => hn i.succ)
        (by omega))).mono Set.Subset.rfl Set.Subset.rfl (by omega)

def low (a : Fin k → BooleanFunction n) := Set.range (matchWord a)

theorem block_library (a : Fin k → BooleanFunction n) (ha : ∀ i, a i ∈ S) (hk : 0 < k) :
    Synthesis interpretation S (low a) (k + 2^k * (k-1)) := by
  let neg := fun i x => !(a i x)
  have hn : Synthesis interpretation S (Set.range neg) k := by
    simpa using Synthesis.family neg (fun _ => 1) (fun i => (Synthesis.of_mem (ha i)).not)
  apply hn.trans
  have h := Synthesis.family (matchWord a) (fun _ => k-1)
    (fun w => match_gate a w (S:=S ∪ Set.range neg) (fun i => Or.inl (ha i))
      (fun i => Or.inr ⟨i,rfl⟩) hk)
  simpa [low,rows] using h

theorem block_leaf (a : Fin k → BooleanFunction n) (v : Table n k)
    (hv : ∀ i, v i ∈ S) (hs : low a ⊆ S) :
    Synthesis interpretation S {decode a v} (2*2^k-1) := by
  let p := fun w x => matchWord a w x && v w x
  have he : combine p univ = decode a v := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [p,combine,matchWord,decode]
  have h : Synthesis interpretation S (Set.range p) (2^k) := by
    simpa [rows] using Synthesis.family p (fun _ => 1) (fun w =>
      (Synthesis.of_mem (hs ⟨w,rfl⟩)).and (Synthesis.of_mem (hv w)))
  have ht := h.trans (combine_cost p (fun w => Or.inr ⟨w,rfl⟩) univ univ_nonempty)
  rw [he,card_univ,rows] at ht
  have : 0 < 2^k := by positivity
  exact ht.mono Set.Subset.rfl Set.Subset.rfl (by omega)

end QGCT.Gap.Tuple
