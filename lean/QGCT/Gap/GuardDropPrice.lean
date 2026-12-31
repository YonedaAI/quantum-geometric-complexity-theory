module

public import QGCT.Gap.GuardCompareExact
public import QGCT.Gap.CutExtension

/-!
# Integer price transfer and arbitrary auxiliary pools

A common restriction provides a whole family of lifted
submodular witnesses at unchanged integer budget. The
batch argument preserves the exact number of reusable
auxiliary pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Drop

variable {ρ : BitString r → BitString n} {a b : BitString n}
  {S V : Pool n} {x y : Wire n} {j : Option (Wire n)}


open Slices.Cut

variable {d c : ℕ}

def restore (h : Minor ρ) (ha : Agree ρ a b) (p : SubmodPrice r c) :
    SubmodPrice n c where
  value S := p.value (kept ρ S) + (credits ρ a b S).card*c
  mono _ _ hs := Nat.add_le_add (p.mono (kept_mono _ hs))
    (Nat.mul_le_mul_right _ (card_le_card (credits_mono _ _ _ hs)))
  free := by
    simp only [credits_inputs ha,card_empty,Nat.zero_mul,Nat.add_zero]
    exact Nat.eq_zero_of_le_zero ((p.mono (kept_inputs h)).trans p.free.le)
  submod S V := by
    have h₁ := p.mono (Set.subset_inter
      (kept_mono ρ (Set.inter_subset_left (s := S) (t := V)))
      (kept_mono ρ Set.inter_subset_right))
    have h₂ := p.submod (kept ρ S) (kept ρ V)
    rw [kept_union]
    linarith only [h₁,h₂,Nat.mul_le_mul_right c (square ρ a b S V)]
  step S o v hv := by
    obtain ⟨j,hr,he⟩ := gate ρ a b S o v hv
    linarith only [run_units p hr,Nat.mul_le_mul_right c he]

theorem reserve (h : Minor ρ) (ha : Agree ρ a b) (S : Pool n) (R N : ℕ) :
    reserveCost (kept ρ S) R N + N*(credits ρ a b S).card ≤ reserveCost S R N := by
  obtain ⟨Z,hz,hr⟩ := reserve_spec S R N
  obtain ⟨d,hd,he⟩ := run h ha hr
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,kept_empty] at hd
  have hu := reserve_le (Z := Z.map (kept ρ)) (by rw [Multiset.card_map,hz] : _ = R)
    (S := kept ρ S) hd
  simp only [bill_add,bill_copies,credits_empty,card_empty,Nat.mul_zero] at he
  omega

open Voting

theorem shift (h : Minor ρ) (ha : Agree ρ a b)
    (hs : U ⊆ kept ρ S) (hd : d ≤ (credits ρ a b S).card)
    (φ : BitString n → BitString r) (hw : coordinates φ ⊆ inputs n)
    (hb : Build ((fun f => f ∘ φ) '' U) S d) : Shift U S d := by
  have hc : poolCost (coordinates φ) = 0 := by
    rw [← batchCost_one,Slices.Lift.batch_inputs hw]
  constructor
  · intro R N
    refine le_antisymm ?_ ((Nat.add_le_add (reserve_mono hs R N)
      (Nat.mul_le_mul_left _ hd)).trans (reserve h ha _ _ _))
    simpa only [hc,zero_add] using reserve_substitute φ U hb R N
  · intro c p
    exact ⟨restore h ha p,Nat.add_le_add (p.mono hs) (Nat.mul_le_mul_right _ hd)⟩
  intro c p
  refine ⟨pullback p φ,?_⟩
  have hp := (p.mono hw).trans p.free.le
  linarith only [build_units p hb,pullback_bound p φ U,hp]

end Drop

end QGCT.Gap.PairTests.Isolation.Guard
