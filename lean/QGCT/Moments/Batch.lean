module

public import QGCT.Moments.Circuits

/-!
# The same moment test for amortized circuit cost

A bounded optimal submodular score defines a possibly much larger
comparison class. A single width-dependent price controls the size of
that entire class, so polynomially many rows still suffice.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib
open QGCT.Voting QGCT.Masking QGCT.Batch
open scoped Classical

namespace QGCT.Moments

variable {n s B k L : ℕ}

def Cheap (s : ℕ) (f : BooleanFunction n) : Prop := maximumPrice {f} ≤ (s:ℝ)

def BatchTest (B k s : ℕ) (f : BooleanFunction n) : Prop :=
  Separates k (tests n B (classExponent n s)) f (Cheap s)

theorem vote_cheap (c : Candidate (n := n) (Cheap s)) :
    maximumPrice {vote c} ≤ ((s+n+1:ℕ) : ℝ) := by
  apply (shifted_price c.1.val c.2.1 c.2.2).trans
  push_cast
  exact add_le_add_left (add_le_add_left c.1.property _) _

theorem batch_ensemble (v : Fin L → Candidate (n := n) (Cheap s)) :
    maximumPrice {majority (fun i => vote (v i))} ≤
      ((L*(s+n+1) + (9*(L-1)+1) : ℕ) : ℝ) := by
  rw [Nat.cast_add, Nat.cast_mul]
  exact majority_price_le _ (fun i => vote_cheap (v i))

theorem BatchTest.lower {f : BooleanFunction n} (h : BatchTest B k s f) :
    (s:ℝ) < maximumPrice {f} := lt_of_not_ge (Separates.escapes h)

theorem BatchTest.circuit_lower {f : BooleanFunction n} (h : BatchTest B k s f) :
    s < size f := by
  have he : (s:ℝ) < (size f:ℝ) := h.lower.trans_le (maximum_complexity _)
  exact_mod_cast he

theorem BatchTest.all_batches {f : BooleanFunction n} (h : BatchTest B k s f)
    {N : ℕ} (hN : 0 < N) : N*s < batchCost {f} N := by
  obtain ⟨_,hb⟩ := bounded_overhead ({f} : Pool n)
  have h₁ := (mul_lt_mul_of_pos_left h.lower (Nat.cast_pos.mpr hN)).trans_le (hb N).1
  exact_mod_cast h₁

theorem batch_converse {f : BooleanFunction n} (hB : 0 < B) (hr : Resolves n B k)
    (h : (reconstruction n B s:ℝ) < maximumPrice {f}) : BatchTest B k s f := by
  rcases empirical_alternative (H := Cheap s) (n := n)
      (class_card n s) hB hr f with ⟨v,rfl⟩|h'
  · exact False.elim (h.not_ge (batch_ensemble v))
  exact h'

theorem price_of_agreement {f g : BooleanFunction n} (hB : 0 < B) (hr : Resolves n B k)
    (h : Agreement f g (2*k)) (hg : Cheap s g) :
    maximumPrice {f} ≤ (reconstruction n B s:ℝ) := by
  by_contra! hf
  exact Separates.disagrees (batch_converse hB hr hf) hg h

/-- The absence of one sparse probe gives a single additive reserve
valid for every batch size, even when the limiting rate is not attained. -/
theorem bounded_reserve {f : BooleanFunction n} (hB : 0 < B) (hr : Resolves n B k)
    (h : ¬ BatchTest B k s f) :
    ∃ a : ℕ, ∀ N, batchCost {f} N ≤ N*reconstruction n B s + a := by
  have he := le_of_not_gt (mt (batch_converse hB hr) h)
  obtain ⟨a,ha⟩ := bounded_overhead ({f} : Pool n)
  refine ⟨a, fun N => ?_⟩
  have h₁ := (ha N).2.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)) (a:ℝ))
  exact_mod_cast h₁

end QGCT.Moments
