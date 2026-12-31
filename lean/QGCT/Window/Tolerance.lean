module

public import QGCT.Window.Joint

/-!
# Agreement flags with arbitrary additive reading error
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

variable {ε : ℝ} {B : ℕ}

/-- Accept the comparison only if every perturbed reading lies
strictly below every possible reading of the all-one target. -/
def stable (ε : ℝ) : Reading := fun _ b =>
  ∀ v : ℝ, |v - Phase.born b| ≤ ε → v < 1-ε

theorem stable_iff (he : 0 ≤ ε) (b : Fin m → Bool) :
    stable ε m b ↔ Phase.born b + 2*ε < 1 := by
  constructor
  · intro h
    have h' := h (Phase.born b + ε) (by simpa using (abs_of_nonneg he).le)
    linarith
  intro h v hv
  linarith [(abs_le.mp hv).2]

theorem stable_excludes (he : 0 ≤ ε) (hm : 0 < m)
    (h : Witness (stable ε) m f H) : ¬ H f := by
  obtain ⟨z,hz⟩ := h
  intro hf
  have h' := (stable_iff he _).mp (hz _ hf (fun _ => false))
  have heq : flags (labelled f z) f (fun _ => false) = fun _ => true := by
    funext i
    have ht : shift (fun _ => false) (z i) = z i := by funext j; simp [shift]
    simp [flags,labelled,ht]
  rw [heq,Phase.born_eq,Fintype.card_fin,all_count,div_self (by positivity)] at h'
  linarith

theorem stable_count (he : 0 ≤ ε) (hm : 0 < m) (b : Fin m → Bool) :
    stable ε m b ↔ (Phase.count b:ℝ) < (1-2*ε)*m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [stable_iff he,Phase.born_eq,Fintype.card_fin,← lt_sub_iff_add_lt,div_lt_iff₀ hp]

theorem stable_of_margin (he : 0 ≤ ε) (hB : 0 < B) (hm : 0 < m)
    (hb : 4 * ε * B ≤ (B:ℝ) - 1)
    (f g : BooleanFunction n) (z : Fin m → BitString n) (a : BitString n)
    (hc : (B:ℝ) * |correlation f z g a| < m) :
    stable ε m (flags (labelled f z) g a) := by
  rw [stable_count he hm]
  have hp : (0:ℝ) < B := by positivity
  have hx := (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans_lt hc
  rw [marked_count] at hx
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) m)]

theorem stable_alternative [Fintype {g // H g}] (hH : Fintype.card {g // H g} ≤ 2^q)
    (he : 0 ≤ ε) (hB : 0 < B) (hb : 4 * ε * B ≤ (B:ℝ) - 1) (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      Witness (stable ε) (tests n B q) f H := by
  have hA (x : BitString n) (c : Candidate H) : |Moments.score f x c| ≤ 1 := by
    simp [Moments.score,abs_mul,sign_abs]
  rcases Game.alternative hA hB (rows n).le (candidate_bound hH) with ⟨v,hv⟩|⟨z,hz⟩
  · exact Or.inl ⟨v,correct v hv⟩
  exact Or.inr ⟨z,fun g hg a =>
    stable_of_margin he hB (by unfold tests Game.samples; positivity) hb f _ _ _ (too_small z hz hg a)⟩

theorem stable_large (he : 0 ≤ ε) (hB : 0 < B) (hb : 4 * ε * B ≤ (B:ℝ) - 1)
    (h : reconstruction n B s < Moments.size f) :
    Witness (stable ε) (tests n B (circuitBits n s)) f (Small s) := by
  rcases stable_alternative (small_card n s) he hB hb f with ⟨v,rfl⟩|h'
  · exact False.elim (h.not_ge (ensemble_bound v))
  exact h'

theorem stable_price (he : 0 ≤ ε) (hB : 0 < B) (hb : 4 * ε * B ≤ (B:ℝ) - 1)
    (h : (reconstruction n B s : ℝ) < maximumPrice {f}) :
    Witness (stable ε) (tests n B (classExponent n s)) f (Cheap s) := by
  rcases stable_alternative (H := Cheap s) (class_card n s) he hB hb f with ⟨v,rfl⟩|h'
  · exact False.elim (h.not_ge (batch_ensemble v))
  exact h'
end QGCT.Window
