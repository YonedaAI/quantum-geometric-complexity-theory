module

public import QGCT.Gap.LiftVoting

/-!
# The extension needs only a linear number of extra gates

The complement switch costs five gates per input. A four-gate
realization of the three-vote majority reads the switched value
once. All copies of the remaining votes are projections.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {k r n : ℕ} {S : Pool n} {a b d t : BooleanFunction n}

theorem switch_cost (hd : d ∈ S) (ht : t ∈ S) :
    Synthesis interpretation S {fun x => d x ^^ (!(t x))} 5 := by
  have hu : (fun x => d x ^^ (!(t x))) = (fun x => !(pairBit d t x)) := by
    funext x
    cases h₁ : d x <;> cases h₂ : t x <;> simp [pairBit,h₁,h₂]
  rw [hu]
  exact (((Synthesis.of_mem hd).or (Synthesis.of_mem ht)).and
    ((Synthesis.of_mem hd).and (Synthesis.of_mem ht)).not).not

theorem feed_cost (k r : ℕ) :
    poolCost (coordinates (feed (k := k) (r := r))) ≤ 5*k := by
  apply (range_cost _).trans
  have hc (i : Fin k) :
      complexity interpretation (single (fun x : Room k r => feed x i)) ≤ 5 := by
    exact (switch_cost (S := inputs _) (d := fun x : Room k r => data x i)
      (t := fun x => flags x 2) ⟨_,rfl⟩ ⟨_,rfl⟩).complexity_le
  simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ => hc i)

theorem selector_cost (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (ht : t ∈ S) :
    Synthesis interpretation S {fun x => med (a x) (b x) (d x ^^ (!(t x)))} 9 := by
  have he (x y z : Bool) : med x y z = ((x && y) || ((x || y) && z)) := by decide +revert
  simp only [he]
  exact ((Synthesis.of_mem ha).and (Synthesis.of_mem hb)).or
    (((Synthesis.of_mem ha).or (Synthesis.of_mem hb)).and (switch_cost hd ht))

def selector (φ : BitString n → Room k r) (d : BooleanFunction n) : BooleanFunction n :=
  fun x => med (flags (φ x) 0) (flags (φ x) 1) (d x ^^ (!(flags (φ x) 2)))

def finish (φ : BitString n → Room k r) (d : BooleanFunction n) : BooleanFunction n :=
  Voting.threshold (halfway r+1) (selector φ d :: scoreVotes φ)

theorem finish_cost (hr : k+4 ≤ 2^r) {φ : BitString n → Room k r}
    (hφ : coordinates φ ⊆ S) (hd : d ∈ S) :
    Synthesis interpretation S {finish φ d} (18*halfway r + 10) := by
  have hf (i : Fin 3) : (fun x => flags (φ x) i) ∈ S :=
    hφ ⟨Fin.natAdd k (Fin.natAdd r i),rfl⟩
  have hc : Synthesis interpretation S {selector φ d} 9 :=
    selector_cost (hf 0) (hf 1) hd (hf 2)
  have hw : wires (selector φ d :: scoreVotes φ) ⊆ S ∪ {selector φ d} := by
    intro f h
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    exact Or.inl (hφ (scoreVotes_wires φ h))
  exact (hc.trans (threshold_synthesis (halfway r+1) _ hw)).mono Set.Subset.rfl
    Set.Subset.rfl (by rw [List.length_cons,scoreVotes_length hr]; omega)

theorem finish_correct (φ : BitString n → Room k r) (g : BooleanFunction k)
    (x : BitString n) (he : d x = g (feed (φ x))) :
    finish φ d x = embed r g (φ x) := by
  apply Bool.eq_iff_iff.mpr
  rw [finish,Voting.threshold,tally,scoreVotes_tally,selector,he]
  change decide (halfway r+1 ≤ (tie g (φ x)).toNat + score (φ x)) = true ↔
    embed r g (φ x) = true
  cases h : tie g (φ x) <;> simp [embed,h]
  omega


end QGCT.Gap.Slices.Lift
