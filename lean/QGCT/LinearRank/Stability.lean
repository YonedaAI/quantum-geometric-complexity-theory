module

public import QGCT.LinearRank.Ceiling

/-!
# Stability and local witnesses

A uniform slack of `τ` in the two-function tests increases the singleton
ceiling by at most `978120 * n * τ`. Consequently any larger singleton
score forces an actual violation on an AND, an OR and their two inputs,
all taken over one common background.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank.Rank

open scoped Classical
open Cslib Cslib.Circuits

variable {n : ℕ} {b τ : ℝ} {p : Rank (BooleanFunction n)}

namespace LocalIngleton

variable (i : p.LocalIngleton τ) (g : GateBound p b)

include i g

theorem singleton_bound (h : p.Free) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * (n : ℝ) + 6) * b + 978120 * n * τ := by
  obtain ⟨Z, hz, _⟩ := i.background g h
  linarith [target_objective g f Z]

theorem linear_bound (h : p.value (inputs n) = 0) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * (n : ℝ) + 6) * b + 978120 * n * τ :=
  i.singleton_bound g (p.free_of_inputs h) f

theorem common_background (h : p.Free) :
    ∃ Z, p.value Z ≤ (39258180 * (n : ℝ) + 2) * b + 978120 * n * τ ∧
      ∀ f, p.gain {f} Z ≤ 10592 * b + 264 * τ := by
  obtain ⟨Z, hz, ht⟩ := i.background g h
  have hm := ht.mean_le_slack (g.contract Z) (i Z)
  rw [objective] at hz
  refine ⟨Z, by linarith [(p.contract Z).mean_nonneg], ?_⟩
  intro f
  change (p.contract Z).value {f} ≤ _
  linarith [target_upper (g.contract Z) f]

theorem tuple_bound (h : p.Free) {ι : Type*} (F : ι → BooleanFunction n) (D : Finset ι) :
    p.value (F '' ↑D) ≤ (39258180 * (n : ℝ) + 2 + 10592 * D.card) * b +
      (978120 * n + 264 * D.card) * τ := by
  obtain ⟨Z, hz, ht⟩ := i.common_background g h
  have hu := p.value_le_of_gain_le (p.gain_image Z F D (fun _ _ => ht _))
  linarith

theorem pool_bound (h : p.value (inputs n) = 0) (S : Pool n) :
    p.value S ≤ (39258180 * (n : ℝ) + 2 + 10592 * Fintype.card S) * b +
      (978120 * n + 264 * Fintype.card S) * τ := by
  have he := i.tuple_bound g (p.free_of_inputs h) id S.toFinset
  simpa only [Set.coe_toFinset, Set.image_id, Set.toFinset_card] using he

end LocalIngleton

theorem ApproxIngleton.linear_bound (i : p.ApproxIngleton τ) (g : GateBound p b)
    (h : p.value (inputs n) = 0) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * (n : ℝ) + 6) * b + 978120 * n * τ :=
  i.local_test.linear_bound g h f

/-- Every excess forces a witness of the specified form. -/
theorem exists_local_violation (g : GateBound p b) (h : p.value (inputs n) = 0)
    {f : BooleanFunction n}
    (hf : (39258180 * (n : ℝ) + 6) * b + 978120 * n * τ < p.value {f}) :
    ∃ (Z : Pool n) (X Y : BooleanFunction n),
      τ < p.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z) := by
  by_contra! he
  have i : p.LocalIngleton τ := fun Z X Y => by rw [andOrGap_eq]; exact he Z X Y
  exact hf.not_ge (i.linear_bound g h f)

/-- A single maximizing witness simultaneously controls every target. -/
theorem exists_extremal_gap (g : GateBound p b) (h : p.value (inputs n) = 0) :
    ∃ (Z : Pool n) (X Y : BooleanFunction n),
      let ξ := p.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
      p.LocalIngleton ξ ∧ ∀ f, p.value {f} ≤ (39258180 * (n : ℝ) + 6) * b + 978120 * n * ξ := by
  let score := fun P : Pool n × BooleanFunction n × BooleanFunction n =>
    (p.contract P.1).andOrGap P.2.1 P.2.2
  obtain ⟨⟨Z, X, Y⟩, _, hm⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hi : p.LocalIngleton ((p.contract Z).andOrGap X Y) :=
    fun S A B => hm (S, A, B) (Finset.mem_univ _)
  refine ⟨Z, X, Y, ?_⟩
  rw [andOrGap_eq] at hi
  exact ⟨hi, hi.linear_bound g h⟩

end QGCT.LinearRank.Rank
