module

public import QGCT.Gap.TupleIndicatorCosts
public import QGCT.Gap.SupportTrim

/-!
# Testing a whole family of joint restrictions

Fix the selector vector arbitrarily. Whenever the resulting
OR is nonconstant, its ordinary complexity plus all selector
coordinates lower-bounds the original circuit. The same holds
for real prices and each finite batch.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Indicator

open PairTests.Isolation
open Slices.Lift (Post)

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}


open Slices

def unionAt (v : Fin k → BooleanFunction n) (w : BitString (k+1)) :=
  mux v ∘ pin n w

theorem union_eq (v : Fin k → BooleanFunction n) (w : BitString (k+1)) (x : BitString n) :
    unionAt v w x = (w 0 || decide (∃ i, w i.succ = true ∧ v i x = true)) :=
  evaluate v x w

structure Lower (h : BooleanFunction n) (g : BooleanFunction m) (r : ℕ) : Prop where
  cost : gates h + r ≤ gates g
  price : maximumPrice {h} + r ≤ maximumPrice {g}
  batch (N : ℕ) : batchCost {h} N + N*r ≤ batchCost {g} N

theorem lower {ρ : BitString n → BitString m} {g : BooleanFunction m} {r : ℕ}
    (hs : Cut.Simple ρ) (he : g ∘ ρ = f) (hf : ¬ Static f)
    (hp : r ≤ (Cut.paid ρ {g}).card) : Lower f g r := by
  have hl : Cut.Live ρ g := fun ⟨b,h⟩ => hf ⟨b,he.symm.trans h⟩
  have hh (N) := Cut.singleton_batch hs hl N
  have hu (N) : batchCost {f} N + N*r ≤ batchCost {g} N := by
    rw [← he]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _).trans (hh N)
  refine ⟨?_,?_,hu⟩
  · simpa only [batchCost_one,Lift.cost_single,one_mul] using hu 1
  have hp' := Cut.price hs {g}
  rw [Cut.project_singleton hl,he] at hp'
  exact (add_le_add_right (Nat.cast_le.mpr hp) _).trans hp'

theorem union_lower (hv : ∀ i, ¬ Static (v i))
    (w : BitString (k+1)) (h : ¬ Static (unionAt v w)) :
    Lower (unionAt v w) (mux v) (k+1) := by
  apply lower (pin_simple n w) rfl h
  have hh : Function.Injective (Fin.natAdd n : Fin (k+1) → Fin (n+(k+1))) := by
    intro i j he
    have he' := congrArg Fin.val he
    change n+i.val = n+j.val at he'
    omega
  conv_lhs => rw [← Fintype.card_fin (k+1),← card_univ,← card_image_of_injective _ hh]
  apply card_le_card
  intro j hj
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  exact Cut.charge (fun hu => hu ⟨w j,funext fun x => Fin.append_right _ _ _⟩)
    (Set.mem_singleton _) (uses hv j) h

theorem selected_lower (hv : ∀ i, ¬ Static (v i)) (i : Fin k) :
    Lower (v i) (mux v) (k+1) := by
  have he : unionAt v (mark i.succ) = v i := cofactor v i
  rw [← he]
  exact union_lower hv _ (he.symm ▸ hv i)

theorem selectors (hv : ∀ i, ¬ Static (v i)) : k ≤ gates (mux v) := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · omega
  have := (selected_lower hv ⟨0,h⟩).cost
  omega

end Indicator

end QGCT.Gap.Tuple
