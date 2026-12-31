module

public import QGCT.Transfer.Prices
public import QGCT.Transfer.Projectors
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis

/-!
# From compressed observations to circuits

A small set of exceptions is cheap to recognize. Any lower bound that has
only bounded variation across a fiber of the observations inherits this
upper bound. The bound is pointwise, so the observation family may vary
with the target.
-/

@[expose] public section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT

variable {n : ℕ}

def truth (f : BooleanFunction n) : Set (BitString n) := { x | f x = true }

def budget (n d : ℕ) : ℕ := d * (2 * n + 2) + 2

lemma budget_mono {d d' : ℕ} (n : ℕ) (h : d ≤ d') : budget n d ≤ budget n d' :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

/-- A conjunction of exclusions, realized by an unrestricted circuit. This includes n = 0. -/
theorem cofinite_circuit (t : Finset (BitString n)) :
    ∃ g : BooleanFunction n, truth g = (↑t)ᶜ ∧
      complexity interpretation (single g) ≤ budget n t.card := by
  let F : BitString n → BooleanFunction n := fun y x => decide (x = y)
  obtain ⟨f, hf, hc⟩ := Synthesis.exists_exists_mem (s := inputs n) t F le_rfl
    (fun i _ => synthesis_minterm (fun j : Fin n => j) i)
  refine ⟨fun x => !f x, ?_, hc.not.complexity_le⟩
  ext x
  simp [truth, ← Bool.not_eq_true, hf, F]

/-- An envelope of all requests for one further restriction. -/
theorem RankModel.circuit (R : RankModel (BitString n)) (f : BooleanFunction n) :
    ∃ g, truth f ⊆ truth g ∧ R.profile (truth f) = R.profile (truth g) ∧
      complexity interpretation (single g) ≤ budget n (R.rank Set.univ - R.rank (truth f)) := by
  obtain ⟨t, ht, he, hr⟩ := R.compress (truth f)
  obtain ⟨g, hg, hc⟩ := cofinite_circuit t
  rw [← hg] at ht he
  exact ⟨g, ht, funext (R.stable ht he.symm), hc.trans (budget_mono n (by omega))⟩

theorem RankModel.price_bound (R : RankModel (BitString n)) (p : Price n) (f : BooleanFunction n)
    (slack : ℕ) (readout : ∀ g, truth f ⊆ truth g → R.profile (truth f) = R.profile (truth g) →
      p.value {f} ≤ p.value {g} + slack) :
    p.value {f} ≤ budget n (R.rank Set.univ - R.rank (truth f)) + slack := by
  obtain ⟨g, hg, he, hc⟩ := R.circuit f
  exact (readout g hg he).trans (Nat.add_le_add_right ((p.circuit_bound g).trans hc) _)

open Module

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem MeetLift.price_bound (L : MeetLift (BitString n) K V) (p : Price n) (f : BooleanFunction n)
    (slack : ℕ) (readout : ∀ g, truth f ⊆ truth g → L.obs (truth f) = L.obs (truth g) →
      p.value {f} ≤ p.value {g} + slack) :
    p.value {f} ≤ budget n (L.rank Set.univ - L.rank (truth f)) + slack := by
  apply L.toRankModel.price_bound p f slack
  intro g h he
  apply readout g h (L.eq_of_rank_eq h _)
  simpa [RankModel.profile, toRankModel] using congrFun he Set.univ

end Linear

section Projective

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {δ : ℝ}

/-- The comparison relation allows arbitrary future contexts and all input vectors. -/
def ProjectiveLift.indistinguishable (L : ProjectiveLift (BitString n) 𝕜 H δ)
    (f g : BooleanFunction n) : Prop :=
  ∀ C, L.rank (C ∩ truth f) = L.rank (C ∩ truth g) ∧
    ∀ x : H, ‖L.obs (C ∩ truth f) x - L.obs (C ∩ truth g) x‖ ≤ δ * ‖x‖

theorem ProjectiveLift.circuit (L : ProjectiveLift (BitString n) 𝕜 H δ) (hd : δ < 1 / 2)
    (f : BooleanFunction n) :
    ∃ g, truth f ⊆ truth g ∧ L.indistinguishable f g ∧
      complexity interpretation (single g) ≤ budget n (L.rank Set.univ - L.rank (truth f)) := by
  obtain ⟨t, ht, hr, he⟩ := L.compress hd (truth f)
  obtain ⟨g, hg, hc⟩ := cofinite_circuit t
  rw [← hg] at ht he
  exact ⟨g, ht, he, hc.trans (budget_mono n (by omega))⟩

/-- Every stable price is small, even if its readout also knows all contextual ranks. -/
theorem ProjectiveLift.price_bound (L : ProjectiveLift (BitString n) 𝕜 H δ) (hd : δ < 1 / 2)
    (p : Price n) (f : BooleanFunction n) (slack : ℕ)
    (readout : ∀ g, truth f ⊆ truth g → L.indistinguishable f g →
      p.value {f} ≤ p.value {g} + slack) :
    p.value {f} ≤ budget n (L.rank Set.univ - L.rank (truth f)) + slack := by
  obtain ⟨g, h, he, hc⟩ := L.circuit hd f
  exact (readout g h he).trans (Nat.add_le_add_right ((p.circuit_bound g).trans hc) _)

end Projective

end QGCT
