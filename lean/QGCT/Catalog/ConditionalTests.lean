module

public import QGCT.Catalog.HelperFloor
public import QGCT.Catalog.NeutralProfiles
public import QGCT.Catalog.Probe

/-!
# An exact transfer criterion from arbitrary pool tests to singleton costs

A test requires a lower bound on a specified pool. Under input neutrality
a test of level b forces on the target f exactly the amount by which b
exceeds the cost of the tested pool with f given as one additional wire.
Taking the maximum over all tests is sharp simultaneously for every f.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

open Auxiliary (price paid paid_value paid_self price_zero)
open Unary (lift lift_neutral envelope envelope_spec envelope_le relative Observed)
open Cslib.Complexity Cslib.Encoding

variable {p : Price m} {A : Pool m → ℕ} {D : Set (Pool m)}

/-- All lower bounds in A are feasible individually. -/
def Sound (A : Pool m → ℕ) := ∀ S, A S ≤ poolCost S

def Meets (A : Pool m → ℕ) (p : Price m) := ∀ S, A S ≤ p.value S

def required (A : Pool m → ℕ) (f : BooleanFunction m) :=
  Finset.univ.sup (fun S => A S - (price f).value S)

theorem required_le (A : Pool m → ℕ) (f : BooleanFunction m) (k : ℕ) :
    required A f ≤ k ↔ ∀ S, A S ≤ k + (price f).value S := by
  rw [required,Finset.sup_le_iff]
  simp only [Finset.mem_univ,forall_const,Nat.sub_le_iff_le_add]

theorem Meets.necessary (ha : Meets A p) (hn : Neutral p) (f : BooleanFunction m) :
    required A f ≤ p.value {f} :=
  (required_le _ _ _).mpr (fun S => (ha S).trans (relative hn f S))

theorem Sound.attain (ha : Sound A) : Meets A (lift (required A)) := by
  intro S
  obtain ⟨g,hg⟩ := envelope_spec (required A) S
  change _ ≤ envelope (required A) S
  rw [← hg,paid_value]
  exact le_min (ha S) ((required_le A g _).mp le_rfl S)

theorem Sound.profile (ha : Sound A) (f : BooleanFunction m) :
    (lift (required A)).value {f} = required A f := by
  refine le_antisymm ?_ (ha.attain.necessary (lift_neutral _) _)
  exact (envelope_le (required A) f _).trans ((paid_self _ _).le.trans (min_le_right _ _))

/-- The exact criterion has no additional compatibility hypothesis on
the proposed profile upper bounds. -/
theorem Sound.feasible (ha : Sound A) (u : BooleanFunction m → ℕ) :
    (∃ p : Price m, Neutral p ∧ Meets A p ∧ ∀ f, p.value {f} ≤ u f) ↔
      ∀ f S, A S ≤ u f + (price f).value S := by
  constructor
  · rintro ⟨p,hn,hp,hu⟩ f
    exact (required_le A f _).mp ((hp.necessary hn f).trans (hu f))
  intro h
  exact ⟨_,lift_neutral _,ha.attain,fun f =>
    (ha.profile f).le.trans ((required_le A f _).mpr (h f))⟩

/-- Matching a list of exact prices is the important special case. -/
def evidence (D : Set (Pool m)) (S : Pool m) := if S ∈ D then poolCost S else 0

theorem sound_evidence (D : Set (Pool m)) : Sound (evidence D) := by
  intro S
  rw [evidence]
  split <;> omega

theorem meets_iff : Meets (evidence D) p ↔ Observed D p := by
  constructor
  · intro h S hs
    exact le_antisymm (greatest_price _ _) (by simpa [evidence,hs] using h S)
  intro h S
  rw [evidence]
  split
  · exact (h S (by assumption)).ge
  exact Nat.zero_le _

def saving (D : Set (Pool m)) (f : BooleanFunction m) := required (evidence D) f

theorem saving_le (D : Set (Pool m)) (f : BooleanFunction m) (k : ℕ) :
    saving D f ≤ k ↔ ∀ S ∈ D, poolCost S ≤ k + (price f).value S := by
  rw [saving,required_le]
  constructor
  · intro h S hs
    simpa [evidence,hs] using h S
  intro h S
  rw [evidence]
  split
  · exact h S (by assumption)
  exact Nat.zero_le _

theorem simultaneous (D : Set (Pool m)) :
    ∃ p : Price m, Neutral p ∧ Observed D p ∧ ∀ f, p.value {f} = saving D f :=
  ⟨_,lift_neutral _,meets_iff.mp (sound_evidence D).attain,(sound_evidence D).profile⟩

theorem savings_calibrated (h : ℕ) (f : BooleanFunction m) :
    saving {S | helpers S ≤ h} f = min (complexity interpretation (single f)) (h+1) := by
  let D := {S : Pool m | helpers S ≤ h}
  obtain ⟨p,hn,hp,hv⟩ := simultaneous D
  have hc : Calibrated p h := fun S hs => hp S hs
  have hu : Observed D (charged m h) := fun S hs => charged_agrees m h S hs
  rw [← charged_singleton]
  exact le_antisymm ((meets_iff.mpr hu).necessary (charged_neutral m h) f)
    (((neutral_calibration hn).mp hc {f}).trans (hv f).le)

theorem fixed_language (D : (m : ℕ) → Set (Pool m)) (L : Language Bool) :
    (∃ p : Prices, (∀ m, Neutral (p m) ∧ Observed (D m) (p m)) ∧
      PolynomiallyBounded (slicePrice p L)) ↔
      PolynomiallyBounded (fun m => saving (D m) (L.slice m)) := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact h.mono_of_le (fun m =>
      (meets_iff.mpr (hp m).2).necessary (hp m).1 (L.slice m))
  intro h
  choose p hp using fun m => simultaneous (D m)
  exact ⟨p,fun m => ⟨(hp m).1,(hp m).2.1⟩,
    h.mono_of_le (fun m => ((hp m).2.2 (L.slice m)).le)⟩

end Sparse

end QGCT.Catalog
