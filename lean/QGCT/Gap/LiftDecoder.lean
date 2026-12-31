module

public import QGCT.Gap.LiftSources

/-!
# Decoding the original word in at most 10k + 12 gates

The low block contains the input word. Count the zero bits with
one extra vote. Retain both constants, all complementary digits,
and all free input projections for the decoding substitution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {k r n : ℕ}

def zeros (k : ℕ) (i : Fin k) : BooleanFunction k := fun x => !(x i)

def votes (k : ℕ) : List (BooleanFunction k) := (fun _ => true) :: List.ofFn (zeros k)

def decoder (k r : ℕ) (x : BitString k) : Room k r :=
  pack x (digits r (votes k) x) true false true

theorem tally_weight (v : Fin k → BooleanFunction n) (x : BitString n) :
    tally (List.ofFn v) x = BitString.weight (fun i => v i x) := by
  rw [tally_sum,List.map_ofFn,List.sum_ofFn,BitString.weight_eq_sum_toNat]
  rfl

theorem tally_votes (x : BitString k) :
    BitString.weight x + tally (votes k) x = k+1 := by
  rw [votes,tally,tally_weight]
  change BitString.weight x + (1+BitString.weight (mirror x)) = _
  have he := weight_pair x
  omega

theorem decode (hr : k+4 ≤ 2^r) (g : BooleanFunction k) : embed r g ∘ decoder k r = g := by
  funext x
  apply embedded hr g
  have he := tally_votes x
  rw [digits_correct _ (by omega)]
  exact he

theorem zeros_cost (k : ℕ) : poolCost (Set.range (zeros k)) ≤ k := by
  apply (range_cost _).trans
  have h (i : Fin k) : complexity interpretation (single (zeros k i)) ≤ 1 := by
    have hp : Synthesis interpretation (inputs k) {fun x => x i} 0 := Synthesis.of_mem ⟨i,rfl⟩
    exact hp.not.complexity_le
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem decoder_cost (k r : ℕ) : poolCost (coordinates (decoder k r)) ≤ 10*k + 12 := by
  let S := inputs k ∪ constants k ∪ Set.range (zeros k)
  have hs : poolCost S ≤ 2+k := by
    apply (union_cost _ _).trans
    apply Nat.add_le_add _ (zeros_cost k)
    apply (union_cost _ _).trans
    rw [cost_free,zero_add]
    exact constants_cost k
  have hw : wires (votes k) ⊆ S := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h
    · exact Or.inl (Or.inr ⟨true,rfl⟩)
    exact Or.inr (List.mem_ofFn.mp h)
  have hu := synthesis_cost (digits_synthesis r hw)
  have hsub : coordinates (decoder k r) ⊆ coordinates (digits r (votes k)) ∪ S := by
    rintro _ ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inr (Or.inl (Or.inl ⟨i,funext fun x => by simp [decoder,pack]⟩))
    | right i =>
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i,funext fun x => by simp [decoder,pack]⟩
      | right i =>
        exact Or.inr (Or.inl (Or.inr ⟨![true,false,true] i,funext fun x => by simp [decoder,pack]⟩))
  apply ((cost_mono hsub).trans hu).trans
  simp only [votes,List.length_cons,List.length_ofFn]
  omega

theorem decode_batch (hr : k+4 ≤ 2^r) (g : BooleanFunction k) (N : ℕ) :
    batchCost {g} N ≤ batchCost {embed r g} N + N*(10*k+12) := by
  have hu := batch_singleton (decoder k r) (embed r g) N
  rw [decode hr,add_comm] at hu
  exact hu.trans (Nat.add_le_add_left ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left _ (decoder_cost k r))) _)


end QGCT.Gap.Slices.Lift
