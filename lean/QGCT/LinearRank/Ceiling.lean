module

public import QGCT.LinearRank.Potential

/-!
# A dimension-free ceiling for Ingleton prices

The rank is evaluated on pools of Boolean functions with free projections
and a uniform budget for each De Morgan gate. The main theorem is
`Rank.Ingleton.linear_bound`. The construction also bounds a whole output
pool by paying a common background cost just once.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Cslib Cslib.Circuits Finset
open QGCT.Coverage (up coord)

namespace Rank

variable {n : ℕ} {b : ℝ}

def Free (p : Rank (BooleanFunction n)) : Prop := ∀ i : Fin n, p.value {coord i} = 0

theorem free_of_inputs (p : Rank (BooleanFunction n)) (h : p.value (inputs n) = 0) : p.Free := by
  intro i
  exact le_antisymm ((p.mono (show ({coord i} : Pool n) ⊆ inputs n from
    Set.singleton_subset_iff.mpr ⟨i, rfl⟩)).trans h.le) (p.nonneg _)

theorem Free.pull_up {p : Rank (BooleanFunction (n+1))} (h : p.Free) : (p.pull up).Free := by
  intro i
  rw [pull_value, Set.image_singleton]
  exact h i.succ

theorem base_objective {p : Rank (BooleanFunction 0)} (g : GateBound p b) :
    ∃ S, p.objective S ≤ 2 * b := by
  let t : BooleanFunction 0 := fun _ => true
  let f : BooleanFunction 0 := fun _ => false
  let S : Pool 0 := {t} ∪ {f}
  have hm : (p.contract S).mean = 0 := by
    have ht (u : BooleanFunction 0) : (p.contract S).value {u} = 0 := by
      apply p.gain_zero
      apply Set.singleton_subset_iff.mpr
      have he : u = fun _ => u (fun _ => false) :=
        funext (fun x => congrArg u (Subsingleton.elim _ _))
      rw [he]
      cases u (fun _ => false)
      · exact Or.inr rfl
      · exact Or.inl rfl
    simp only [mean, ht, Fintype.expect_const]
  refine ⟨S, ?_⟩
  rw [objective, hm, mul_zero, add_zero]
  have h₁ : p.value {t} ≤ b := by simpa only [gain_empty] using g.const ∅ true
  have h₂ : p.value {f} ≤ b := by simpa only [gain_empty] using g.const ∅ false
  exact (p.subadd {t} {f}).trans (by linarith)

variable {p : Rank (BooleanFunction n)}

/-- A small background which is stationary at the current input length.
The same induction allows a uniform slack in the local tests. -/
theorem LocalIngleton.background {τ : ℝ} (i : p.LocalIngleton τ) (g : GateBound p b) (h : p.Free) :
    ∃ Z, p.objective Z ≤ (39258180 * (n : ℝ) + 2) * b + 978120 * n * τ ∧
      (p.contract Z).Stationary := by
  induction n with
  | zero =>
    obtain ⟨S, hs⟩ := base_objective g
    obtain ⟨Z, hz, ht⟩ := p.exists_stationary S
    exact ⟨Z, by simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero] using hz.trans hs, ht⟩
  | succ n ih =>
    obtain ⟨S, hs, ht⟩ := ih (p := p.pull up) (i.pull (fun x : BitString (n+1) => Fin.tail x))
      (g.pull (fun x : BitString (n+1) => Fin.tail x)) h.pull_up
    obtain ⟨Z, hz, hu⟩ := p.exists_stationary (up '' S)
    have he := objective_succ_slack g i (h 0) ht
    refine ⟨Z, ?_, hu⟩
    rw [Nat.cast_succ]
    linarith

namespace Ingleton

variable (i : p.Ingleton) (g : GateBound p b)

include i g

theorem background (h : p.Free) :
    ∃ Z, p.objective Z ≤ (39258180 * (n : ℝ) + 2) * b ∧ (p.contract Z).Stationary := by
  simpa only [mul_zero, add_zero] using i.approx.local_test.background g h

/-- All targets have bounded residual rank over one common background,
independently of the input length. -/
theorem common_background (h : p.Free) :
    ∃ Z, p.value Z ≤ (39258180 * (n : ℝ) + 2) * b ∧
      ∀ f, p.gain {f} Z ≤ 10592 * b := by
  obtain ⟨Z, hz, ht⟩ := i.background g h
  have hm := ht.mean_le (g.contract Z) (i.contract Z)
  rw [objective] at hz
  refine ⟨Z, by linarith [(p.contract Z).mean_nonneg], ?_⟩
  intro f
  change (p.contract Z).value {f} ≤ _
  linarith [target_upper (g.contract Z) f]

theorem singleton_bound (h : p.Free) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * (n : ℝ) + 6) * b := by
  obtain ⟨Z, hz, _⟩ := i.background g h
  linarith [target_objective g f Z]

/-- A real Ingleton polymatroid that is free on the projections and
charges at most `b` per shared gate can assign only linear singleton rank. -/
theorem linear_bound (h : p.value (inputs n) = 0) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * (n : ℝ) + 6) * b :=
  i.singleton_bound g (p.free_of_inputs h) f

/-- Simultaneous bound for any finite tuple, even with repeated outputs. -/
theorem tuple_bound (h : p.Free) {ι : Type*} (F : ι → BooleanFunction n) (D : Finset ι) :
    p.value (F '' ↑D) ≤ (39258180 * (n : ℝ) + 2 + 10592 * D.card) * b := by
  obtain ⟨Z, hz, ht⟩ := i.common_background g h
  have hu := p.value_le_of_gain_le (p.gain_image Z F D (fun _ _ => ht _))
  linarith

theorem pool_bound (h : p.value (inputs n) = 0) (S : Pool n) :
    p.value S ≤ (39258180 * (n : ℝ) + 2 + 10592 * Fintype.card S) * b := by
  have he := i.tuple_bound g (p.free_of_inputs h) id S.toFinset
  simpa only [Set.coe_toFinset, Set.image_id, Set.toFinset_card] using he

end Ingleton

end Rank

end QGCT.LinearRank
