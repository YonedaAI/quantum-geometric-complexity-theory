module

public import QGCT.Catalog.UnaryProfiles
public import QGCT.Catalog.Budgeted

/-!
# Singleton profiles under input neutrality

Here the exact constraints compare every ordered pair, with the relative
complexity of a single additional wire as the directed distance. The
least cost of using any one paid wire gives the greatest extension.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse
open Auxiliary (paid paid_value paid_self price price_greatest over over_zero include_inputs)

variable {S T : Pool m} {f g : BooleanFunction m} {v : BooleanFunction m → ℕ}

/-- The full directed collection of conditions on singleton values. -/
structure Compatible (v : BooleanFunction m → ℕ) : Prop where
  le (f : BooleanFunction m) : v f ≤ complexity interpretation (single f)
  bound (f g : BooleanFunction m) : v f ≤ v g + Auxiliary.dist f g

theorem relative {p : Price m} (h : Neutral p) (g : BooleanFunction m) (S : Pool m) :
    p.value S ≤ p.value {g} + (price g).value S := by
  let Y := insert g (inputs m)
  have hY : p.value Y = p.value {g} := by simpa [Y] using h {g}
  have hu := price_greatest _ (over_zero p g) S
  change p.value (S ∪ Y) - p.value Y ≤ _ at hu
  have hl : p.value S ≤ p.value (S ∪ Y) := p.mono Set.subset_union_left
  omega

theorem Compatible.of_price {p : Price m} (h : Neutral p) :
    Compatible (fun f => p.value {f}) where
  le := p.circuit_bound
  bound f g := relative h g {f}

theorem possible (v : BooleanFunction m → ℕ) (S : Pool m) :
    ∃ n, ∃ g, (paid g (v g)).value S = n :=
  ⟨_,fun _ => false,rfl⟩

def envelope (v : BooleanFunction m → ℕ) (S : Pool m) := Nat.find (possible v S)

theorem envelope_spec (v : BooleanFunction m → ℕ) (S : Pool m) :
    ∃ g, (paid g (v g)).value S = envelope v S :=
  Nat.find_spec (possible v S)

theorem envelope_le (v : BooleanFunction m → ℕ) (g : BooleanFunction m) (S : Pool m) :
    envelope v S ≤ (paid g (v g)).value S :=
  Nat.find_min' (possible v S) ⟨g,rfl⟩

def lift (v : BooleanFunction m → ℕ) : Price m where
  value := envelope v
  mono S T h := by
    obtain ⟨g,hg⟩ := envelope_spec v T
    exact (envelope_le v g S).trans (((paid g (v g)).mono h).trans hg.le)
  free := by
    obtain ⟨g,hg⟩ := envelope_spec v (inputs m)
    exact hg.symm.trans (paid g (v g)).free
  step S o w hw := by
    obtain ⟨g,hg⟩ := envelope_spec v S
    exact (envelope_le v g _).trans (((paid g (v g)).step S o w hw).trans
      (Nat.add_le_add_right hg.le _))

theorem lift_neutral (v : BooleanFunction m → ℕ) : Neutral (lift v) := by
  intro S
  refine le_antisymm ?_ ((lift v).mono Set.subset_union_left)
  obtain ⟨g,hg⟩ := envelope_spec v S
  apply (envelope_le v g _).trans
  change _ ≤ envelope v S
  rw [← hg,paid_value,paid_value,cost_inputs,include_inputs]

theorem lift_singleton (h : Compatible v) (f : BooleanFunction m) :
    (lift v).value {f} = v f := by
  change envelope v {f} = _
  apply le_antisymm
  · exact (envelope_le v f _).trans ((paid_self _ _).le.trans (min_le_right _ _))
  obtain ⟨g,hg⟩ := envelope_spec v {f}
  rw [← hg,paid_value]
  exact le_min ((h.le f).trans (optimalPrice_singleton f).ge) (h.bound f g)

theorem lift_greatest {p : Price m} (hp : Neutral p) (hv : ∀ f, p.value {f} ≤ v f)
    (S : Pool m) : p.value S ≤ (lift v).value S := by
  obtain ⟨g,hg⟩ := envelope_spec v S
  change _ ≤ envelope v S
  rw [← hg,paid_value]
  exact le_min (greatest_price _ _) ((relative hp g S).trans (Nat.add_le_add_right (hv g) _))

theorem neutral_profile_iff (v : BooleanFunction m → ℕ) :
    (∃ p : Price m, Neutral p ∧ ∀ f, p.value {f} = v f) ↔ Compatible v := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [← funext h]
    exact Compatible.of_price hp
  exact fun h => ⟨lift v,lift_neutral v,lift_singleton h⟩

/-- The relative circuit cost is exactly the largest directed difference
between singleton values of a price unchanged by adjoining the inputs. -/
theorem directed (f g : BooleanFunction m) :
    IsGreatest {d | ∃ p : Price m, Neutral p ∧ d = p.value {f} - p.value {g}}
      (Auxiliary.dist f g) := by
  refine ⟨⟨price g,include_inputs g,?_⟩,?_⟩
  · rw [Auxiliary.price_zero,Nat.sub_zero]
    rfl
  rintro d ⟨p,hp,rfl⟩
  have h := (Compatible.of_price hp).bound f g
  omega

end Unary

end QGCT.Catalog
