module

public import QGCT.Gap.TuplePieces

/-!
# A width-sensitive upper bound on simultaneous cost

After building the common library, q further gates per target
suffice. This uses the nonemptiness of the index family and
avoids a charge per output when the library is already complete.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {q : ℕ}

def combine {ι : Type*} (f : ι → BooleanFunction n) (I : Finset ι) : BooleanFunction n :=
  fun x => decide (∃ i ∈ I, f i x = true)

theorem combine_cost {ι : Type*} (f : ι → BooleanFunction n) (hf : ∀ i, f i ∈ S)
    (I : Finset ι) (hi : I.Nonempty) :
    Synthesis interpretation S {combine f I} (I.card - 1) := by
  induction I using Finset.induction_on with
  | empty => simp at hi
  | @insert i I h ih =>
    rw [card_insert_of_notMem h,Nat.add_one_sub_one]
    rcases I.eq_empty_or_nonempty with rfl|hI
    · have he : combine f (insert i ∅) = f i := by
        funext x
        simp [combine]
      rw [he,card_empty]
      exact Synthesis.of_mem (hf i)
    have he : combine f (insert i I) = (fun x => f i x || combine f I x) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [combine]
    rw [he]
    apply ((Synthesis.of_mem (hf i)).or (ih hI)).mono Set.Subset.rfl Set.Subset.rfl
    have := card_pos.mpr hI
    omega

theorem assemble (L : Layout n q b) (f : BooleanFunction n) :
    Synthesis interpretation (inputs n ∪ library L) {f} q := by
  let p j := piece L j (pattern L f j)
  have hp (j) : p j ∈ inputs n ∪ library L := Or.inr ⟨(j,pattern L f j),rfl⟩
  have h := combine_cost p hp univ univ_nonempty
  have he : combine p univ = f := by
    refine Eq.trans ?_ (reconstruct L f)
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [combine,p]
  rw [he,card_univ,Fintype.card_fin,
    Nat.add_one_sub_one] at h
  exact h

theorem wide (v : Table n d) (hb : 0 < b) :
    poolCost (Set.range v) ≤
      (2^n / b + 1)*2^b*(b*(2*n+2)+1) + 2^d*(2^n / b) := by
  obtain ⟨L⟩ := pack n hb
  apply cost_from_inputs
  apply (library_cost L).trans
  have h := Synthesis.family v (fun _ => 2^n / b) (fun _ => assemble L _)
  simpa [rows] using h

end QGCT.Gap.Tuple
