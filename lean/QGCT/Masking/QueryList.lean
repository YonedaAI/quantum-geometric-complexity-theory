module

public import QGCT.Masking.QueryUnrestricted

/-!
# Reconstruction from one fixed length of signed lists

For an arbitrary reference g take the comparison family consisting of
g and all linear parities. A single length m=(4B)²(2n+3) therefore
suffices. The majority returned in the positive case uses only these
functions, their translates, and their output complements.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Amplifier

variable {n m t B s : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def family (g h : BooleanFunction n) := h = g ∨ ∃ w, character w = h

theorem family_card (g : BooleanFunction n) :
    Fintype.card {h // family g h} ≤ 2^(n+1) := by
  let u : Option (BitString n) → {h // family g h}
    | none => ⟨g,Or.inl rfl⟩
    | some w => ⟨character w,Or.inr ⟨w,rfl⟩⟩
  have hu : Function.Surjective u := by
    rintro ⟨h,hg|⟨w,rfl⟩⟩
    · subst h
      exact ⟨none,rfl⟩
    exact ⟨some w,rfl⟩
  apply (Fintype.card_le_of_surjective u hu).trans
  rw [Fintype.card_option,rows,pow_succ]
  have : 0 < 2^n := by positivity
  omega

def width (n B : ℕ) := tests n B (n+1)

theorem width_eq (n B : ℕ) : width n B = (4*B)^2*(2*n+3) := by
  unfold width tests Game.samples
  ring

theorem width_pos (n : ℕ) (hB : 0 < B) : 0 < width n B := by rw [width_eq]; positivity

def value (B t : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n) (h : BooleanFunction n) :=
  (B:ℝ)^2 * Moments.response t u z h / ((2:ℝ)^n * m^(2*t))

def Checks (f g : BooleanFunction n) (t B m : ℕ) (ε : ℝ) : Prop :=
  ∀ (u : BooleanFunction n) (z : Fin m → BitString n), Bounded B u z →
    |value B t u z f - value B t u z g| ≤ ε

theorem Checks.symm (h : Checks f g t B m ε) : Checks g f t B m ε := by
  intro u z hb
  rw [abs_sub_comm]
  exact h u z hb

theorem checks_of_close (h : Close f g t ε) (hm : 0 < m) (he : 0 ≤ ε) :
    Checks f g t B m ε := by
  intro u z hb
  cases t with
  | zero => simpa [value,Moments.response] using he
  | succ d =>
    have hh (v : BooleanFunction n) (a : BitString n) :
        (trial hb hm d).accept (translates v a) = value B (d+1) u z v := by
      rw [trial_formula,translation]
      rfl
    exact h.constant_gap (trial hb hm d) (hh f) (hh g)

theorem Checks.recovers (h : Checks f g t B (width n B) ε) (hB : 0 < B)
    (hr : Resolves n B t) (he : 2*ε*2^n ≤ (B:ℝ)^2) :
    ∃ v : Fin (Game.samples B n) → Candidate (family g), majority (fun i => vote (v i)) = f := by
  apply (alternative (family_card g) (fun w => Or.inr ⟨w,rfl⟩) hB hr f).resolve_right
  rintro ⟨z,hz,hh⟩
  have hm := width_pos n hB
  have hu := (le_abs_self _).trans (h f z hz)
  unfold value at hu
  rw [← sub_div,div_le_iff₀ (by positivity)] at hu
  have h₁ := mul_lt_mul_of_pos_left (hh g (Or.inl rfl))
    (by positivity : (0:ℝ) < (B:ℝ)^2)
  have h₂ := mul_le_mul_of_nonneg_left (response_self (k := t) f z)
    (sq_nonneg (B:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ (width n B:ℝ)^(2*t))
  unfold width at h₃ hu
  linarith only [hu,h₁,h₂,h₃]

theorem Checks.transfer (h : Checks f g t B (width n B) ε) (hB : 0 < B)
    (hr : Resolves n B t) (he : 2*ε*2^n ≤ (B:ℝ)^2) :
    size f ≤ reconstruction n B (size g+6*(n+1)) ∧
    batchSize f ≤ reconstruction n B (batchSize g+6*(n+1)) := by
  obtain ⟨v,rfl⟩ := h.recovers hB hr he
  have hs (u) (hu : family g u) : Moments.Small (size g+6*(n+1)) u := by
    rcases hu with rfl|⟨w,rfl⟩
    · exact Nat.le_add_right _ _
    exact character_small (Nat.le_add_left _ _) _
  have hp (u) (hu : family g u) : Cheap (batchSize g+6*(n+1)) u := by
    rcases hu with rfl|⟨w,rfl⟩
    · exact Nat.ceil_le.mp (Nat.le_add_right (batchSize u) _)
    exact character_cheap (Nat.le_add_left _ _) _
  exact ⟨ensemble_bound (s := size g+6*(n+1)) (fun i =>
    (⟨(v i).1.val,hs _ (v i).1.property⟩,(v i).2)),
    Nat.ceil_le.mpr (batch_ensemble (s := batchSize g+6*(n+1)) (fun i =>
      (⟨(v i).1.val,hp _ (v i).1.property⟩,(v i).2)))⟩

end Coherent.Amplifier

end QGCT.Masking
