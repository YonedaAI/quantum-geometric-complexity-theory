module

public import QGCT.Gap.DualWindow

/-!
# Relative two-row synthesis with both constants present

The minimum cost of one pool starting with a fixed set of wires
is itself a profile-invariant gate price. This converts the binary
descent-rank bound to a native finite exchange execution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d c k : ℕ} {S T : Pool n}

def relativeCost (d : ℕ) (S T : Pool n) :=
  sInf {c | Run (invariantRules n d) {S} {T} c}

theorem relativeCost_le (h : Run (invariantRules n d) {S} {T} c) :
    relativeCost d S T ≤ c :=
  Nat.sInf_le (s := {c | Run (invariantRules n d) {S} {T} c}) h

theorem relativeCost_spec (d : ℕ) (S T : Pool n) :
    Run (invariantRules n d) {S} {T} (relativeCost d S T) :=
  Nat.sInf_mem (s := {c | Run (invariantRules n d) {S} {T} c})
    ⟨_,visible_run d ((discard_run (Set.empty_subset S)).trans (pool_run T))⟩

def relativePrice (d : ℕ) (S : Pool n) : Price n where
  value := relativeCost d S
  mono _ U h := relativeCost_le ((relativeCost_spec d S U).trans (visible_run d (discard_run h)))
  free := Nat.eq_zero_of_le_zero (relativeCost_le (visible_run d
    ((discard_run (Set.empty_subset S)).trans (seed_run n))))
  step T o v hv := relativeCost_le
    ((relativeCost_spec d S T).trans (visible_run d (gate_run T o v hv)))

theorem relative_invariant (d : ℕ) (S : Pool n) : ProfileInvariant d (relativePrice d S).value := by
  have hu (U : Pool n) : relativeCost d S (hull d U) = relativeCost d S U :=
    le_antisymm (relativeCost_le ((relativeCost_spec d S U).trans (hull_run Set.Subset.rfl)))
      ((relativePrice d S).mono (hull_extensive _ _))
  intro T U h
  change relativeCost d S T = relativeCost d S U
  rw [← hu T,profile_eq_iff.mp h,hu]

theorem relative_two (hc : HasConstants S) (r : BitString n → ℕ)
    (hm : ∀ x y, precedes S x y → r x ≤ r y)
    (he : ∀ x y, precedes S x y → r x = r y → precedes T x y)
    (hk : ∀ x, r x < 2^k) :
    ∃ c ≤ k, Run (invariantRules n 2) {S} {T} c := by
  obtain ⟨U,hs,hu,hr⟩ := binary_reduce (price_budget (relativePrice 2 S)) (relative_invariant 2 S)
    r hc hm (k := k) (fun x y _ => by rw [Nat.div_eq_of_lt (hk x),Nat.div_eq_of_lt (hk y)])
  have ht : T ⊆ hull 2 U := by
    intro f hf
    exact (hull_two (hc.mono hs)).mpr (fun x y h => he x y (h.restrict hs) (hr x y h) f hf)
  have hz : (relativePrice 2 S).value S = 0 :=
    Nat.eq_zero_of_le_zero (relativeCost_le (Run.refl _))
  rw [hz,zero_add,mul_one] at hu
  exact ⟨_,hu,(relativeCost_spec 2 S U).trans (hull_run ht)⟩

theorem starting_run (d : ℕ) (S : Pool n) :
    Run (invariantRules n d) {∅} {S} (profileCost d S) := by
  obtain ⟨U,hu,hs⟩ := profileCost_spec d S
  exact hu.run.trans (hull_run hs)

end QGCT.Gap.Slices
