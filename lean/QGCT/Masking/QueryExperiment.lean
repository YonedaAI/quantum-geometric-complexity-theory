module

public import QGCT.Masking.QueryClose

/-!
# Query experiments around arbitrary Boolean reference tables

A change is queried relative to a fixed reference. The interleaved
unitaries can absorb its XOR oracle. An incidence bound at every
address therefore controls the signed bias over an arbitrary family,
including subfamilies selected by the sign of the bias.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Noise

namespace Coherent

variable {n t : ℕ}

/-- A fixed quantum experiment with one binary effect. The input
table is supplied only through its reversible bit oracle. -/
structure Experiment (n t : ℕ) where
  Z : Type
  [finite : Fintype Z]
  x : Space n Z
  unit : ‖x‖ = 1
  U : Gates n Z
  A : Module.End ℂ (Space n Z)
  symm : A.IsSymmetric
  effect : IsEffect A

attribute [instance] Experiment.finite

namespace Experiment

variable (E : Experiment n t)

def accept (f : BooleanFunction n) : ℝ := prob E.A (queryRun E.x E.U (bitOracle E.Z f) t)

def around (g : BooleanFunction n) : Gates n E.Z := fun j =>
  (bitOracle E.Z g).trans (E.U j)

theorem xor_oracle (Z : Type*) [Fintype Z] (g f : BooleanFunction n) (v : Space n Z) :
    bitOracle Z g (bitOracle Z (combine g f) v) = bitOracle Z f v := by
  apply PiLp.ext
  rintro ⟨⟨a,z⟩,b⟩
  simp [combine,← Bool.xor_assoc]

theorem relative (g f : BooleanFunction n) (r : ℕ) :
    queryRun E.x (E.around g) (bitOracle E.Z (combine g f)) r =
      queryRun E.x E.U (bitOracle E.Z f) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [queryRun,queryRun,ih,around,LinearIsometryEquiv.trans_apply,xor_oracle]

theorem original (g : BooleanFunction n) :
    queryRun E.x (E.around g) (ident _) t = queryRun E.x E.U (bitOracle E.Z g) t := by
  have h : combine g g = emptyTable n := by funext; simp [combine,emptyTable]
  simpa only [h,empty_oracle] using E.relative g g t

theorem signed {F : Finset (BooleanFunction n)} {b : ℕ} {g : BooleanFunction n}
    (hb : ∀ a, #{f ∈ F | f a ≠ g a} ≤ b) :
    |∑ f ∈ F, (E.accept g - E.accept f)| ≤ 4 * (t:ℝ)^2 * b := by
  let u (f : F) := combine g f.val
  have hi (a : BitString n) :
      addressIncidence (fun _ => 1) (emptyTable n) u a ≤ b := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (hb a)
    rw [← sum_boole,← sum_attach F] at hh
    have he (f : F) : emptyTable n a ≠ u f a ↔ f.val a ≠ g a := by
      change false ≠ (g a ^^ f.val a) ↔ _
      cases g a <;> cases f.val a <;> decide
    simp only [addressIncidence,he]
    exact hh
  have h := bitOracle_budget E.Z (emptyTable n) u (fun _ => 1) (fun _ => zero_le_one) b hi
  rw [empty_oracle] at h
  have hh := bias (fun f => xor_involutive E.Z (u f)) h (by positivity) E.x E.unit
    (E.around g) t E.symm E.effect
  simp only [original,u,relative] at hh
  rw [← sum_attach F]
  exact hh

/-- Select the two signs separately. This controls the sum of
absolute biases even when a few tables behave very differently. -/
theorem absolute {F : Finset (BooleanFunction n)} {b : ℕ} {g : BooleanFunction n}
    (hb : ∀ a, #{f ∈ F | f a ≠ g a} ≤ b) :
    ∑ f ∈ F, |E.accept g - E.accept f| ≤ 8 * (t:ℝ)^2 * b := by
  classical
  let p := fun f => 0 ≤ E.accept g - E.accept f
  have hh (q : BooleanFunction n → Prop) [DecidablePred q] :
      |∑ f ∈ F.filter q, (E.accept g - E.accept f)| ≤ 4 * (t:ℝ)^2 * b :=
    E.signed fun a => (card_le_card (filter_subset_filter _ (filter_subset q F))).trans (hb a)
  rw [← sum_filter_add_sum_filter_not F p]
  have h₁ := (abs_le.mp (hh p)).2
  have h₂ := neg_le.mp (abs_le.mp (hh (fun f => ¬ p f))).1
  rw [← sum_neg_distrib] at h₂
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring))
  exact (congrArg₂ (· + ·)
    (sum_congr rfl fun _ hf => abs_of_nonneg (mem_filter.mp hf).2)
    (sum_congr rfl fun _ hf => abs_of_neg (lt_of_not_ge (mem_filter.mp hf).2))).le

end Experiment
end Coherent

end QGCT.Masking
