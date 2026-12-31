module

public import QGCT.Catalog.Helpers
public import QGCT.Separation.Prices

/-!
# The pointwise least price agreeing on all bounded-helper requests

Starting from any requested pool and the inputs, follow gates internal
to one shortest program. Each new member lowers the remaining helper
count by one at unchanged true cost. Stop at the prescribed helper
budget. Pricing these steps in reverse proves the exact lower bound for
every other request simultaneously.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

open Cslib.Complexity Cslib.Encoding

variable {S : Pool m} {p : Price m} {d h : ℕ}

theorem helper_step (hi : inputs m ⊆ S) (hs : 0 < helpers S) :
    ∃ f ∉ S, Next S f ∧ poolCost (insert f S) = poolCost S ∧
      helpers (insert f S) + 1 = helpers S := by
  obtain ⟨P,hP⟩ := poolCost_spec S
  let U := available interpretation P
  have hu : Internal U := Internal.available P
  have he : ∃ f ∈ U, Next S f ∧ f ∉ S := by
    by_contra hn
    have hc : ClosedInside U S :=
      ⟨hi,fun {f} hf hg => by_contra fun ht => hn ⟨f,hf,hg,ht⟩⟩
    have ht : S = U := Set.Subset.antisymm hP (hu.2 S hc)
    rw [ht,internal_helpers hu] at hs
    omega
  obtain ⟨f,hf,hg,hn⟩ := he
  have hc : poolCost (insert f S) = poolCost S :=
    le_antisymm (poolCost_le P (Set.insert_subset hf hP)) ((optimalPrice m).mono
      (Set.subset_insert _ _))
  refine ⟨f,hn,hg,hc,?_⟩
  rw [helpers,outputs_fresh hn hi,hc]
  unfold helpers at hs ⊢
  omega

theorem Calibrated.lower_aux (hp : Calibrated p h) (hi : inputs m ⊆ S)
    (hd : helpers S ≤ d) : (charged m h).value S ≤ p.value S := by
  induction d generalizing S with
  | zero =>
    rw [hp _ (by omega)]
    exact greatest_price _ _
  | succ d ih =>
    by_cases hs : helpers S ≤ h
    · rw [hp _ hs]
      exact greatest_price _ _
    obtain ⟨f,hf,⟨o,v,hv,he⟩,hc,ht⟩ := helper_step hi (by omega)
    have hu := ih (hi.trans (Set.subset_insert f _)) (by omega)
    have hh := p.step S o v hv
    rw [he] at hh
    rw [charged_value,hc,outputs_fresh hf hi] at hu
    rw [charged_value]
    have := add_helpers S
    omega

theorem Calibrated.lower (hp : Calibrated p h) (S : Pool m) :
    (charged m h).value S ≤ p.value (S ∪ inputs m) := by
  rw [← charged_neutral m h S]
  exact hp.lower_aux Set.subset_union_right le_rfl

theorem neutral_calibration (hn : Neutral p) :
    Calibrated p h ↔ ∀ S, (charged m h).value S ≤ p.value S := by
  constructor
  · intro hp S
    exact (hp.lower S).trans (hn S).le
  intro hs S hh
  exact le_antisymm (greatest_price _ _) ((charged_agrees m h S hh).ge.trans (hs S))

/-- The complete range of attainable values on an arbitrary request,
under exact calibration and input neutrality. -/
theorem attainable_iff (S : Pool m) (h r : ℕ) :
    (∃ p : Price m, Neutral p ∧ Calibrated p h ∧ p.value S = r) ↔
      min (poolCost S) (outputs S+h) ≤ r ∧ r ≤ poolCost S := by
  constructor
  · rintro ⟨p,hn,hp,rfl⟩
    exact ⟨(neutral_calibration hn).mp hp S,greatest_price _ _⟩
  rintro ⟨hl,hr⟩
  let t := max h (r - outputs S)
  have ht : h ≤ t := le_max_left _ _
  have huv : (charged m t).value S = r := by
    rw [charged_value]
    have := outputs_le S
    unfold t
    omega
  exact ⟨charged m t,charged_neutral _ _,fun T hT =>
    charged_agrees _ _ T (hT.trans ht),huv⟩

theorem programs_iff (hn : Neutral p) :
    (∀ k (P : Program signature m k),
      p.value (available interpretation P) = poolCost (available interpretation P)) ↔
      ∀ S, outputs S ≤ p.value S := by
  constructor
  · intro hp
    have hs : Calibrated p 0 := by
      intro S hh
      have hu : Internal (S ∪ inputs m) := by
        apply (internal_iff _).mpr
        have hl := Set.ncard_le_ncard
          (show inputs m ⊆ S ∪ inputs m from Set.subset_union_right)
        rw [inputs_card] at hl
        have he := add_helpers S
        rw [outputs_count] at he
        rw [cost_inputs]
        omega
      obtain ⟨k,P,hP⟩ := (full_iff _).mp hu
      rw [← hn S,← cost_inputs S,← hP,hp]
    intro S
    have ht := (neutral_calibration hn).mp hs S
    rwa [charged_value,Nat.add_zero,min_eq_right (outputs_le S)] at ht
  intro hs k P
  have he := add_helpers (available interpretation P)
  rw [internal_helpers (Internal.available P),Nat.add_zero] at he
  exact le_antisymm (greatest_price _ _) (he.ge.trans (hs _))

/-- With any polynomial allowance of helpers the least matching price
has polynomial singleton cost on every language simultaneously. -/
theorem polynomial_floor {h : ℕ → ℕ} (hh : PolynomiallyBounded h) (L : Language Bool) :
    PolynomiallyBounded (slicePrice (fun m => charged m (h m)) L) := by
  have ht : PolynomiallyBounded (fun m => h m + 1) := by fun_prop
  exact ht.mono_of_le (fun m => (charged_singleton (h m) (L.slice m)).le.trans (min_le_right _ _))

end Sparse

end QGCT.Catalog
