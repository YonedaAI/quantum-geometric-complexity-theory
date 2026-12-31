module

public import QGCT.Moments.Probe
public import QGCT.Voting.Majority

/-!
# Uniform empirical separation or majority reconstruction

The comparison family is arbitrary. A single list of signed rows
works simultaneously against all of it. If such a certificate is
absent, a strict majority of translated, possibly complemented family
members equals the target on every input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib
open QGCT.Masking QGCT.Voting
open scoped Classical

namespace QGCT.Moments

variable {n B k m q : ℕ}

def Variant (g : BooleanFunction n) (a : BitString n) (b : Bool) : BooleanFunction n :=
  fun x => g (shift a x) ^^ b

def Separates (k m : ℕ) (f : BooleanFunction n) (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, ∀ g, H g → 2*response k f z g < response k f z f

/-- Compare to a fixed, public threshold instead of the target response. -/
def Detects (k m : ℕ) (f : BooleanFunction n) (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, ∀ g, H g → 2*response k f z g < (m:ℝ)^(2*k)

def tests (n B q : ℕ) := Game.samples B (q+n+1)

variable {H : BooleanFunction n → Prop} {f : BooleanFunction n}

theorem Detects.separates (h : Detects k m f H) : Separates k m f H := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun g hg => (hz g hg).trans_le (response_self f z)⟩

theorem Separates.escapes (h : Separates k m f H) : ¬ H f := by
  obtain ⟨z,hz⟩ := h
  intro hf
  linarith only [hz f hf,response_nonneg (k := k) f z f]

theorem Separates.disagrees (h : Separates k m f H) {g : BooleanFunction n} (hg : H g) :
    ¬ Agreement f g (2*k) := by
  obtain ⟨z,hz⟩ := h
  intro he
  have hc := hz g hg
  rw [← response_eq he f z] at hc
  linarith only [hc, response_nonneg (k := k) f z f]

abbrev Candidate (H : BooleanFunction n → Prop) :=
  {g // H g} × BitString n × Bool

def vote (c : Candidate H) : BooleanFunction n := Variant c.1.val c.2.1 c.2.2

def score (f : BooleanFunction n) (x : BitString n) (c : Candidate H) : ℝ :=
  sign (f x) * sign (vote c x)

theorem correct (v : Fin m → Candidate H)
    (h : ∀ x, 0 < ∑ t, score f x (v t)) :
    majority (fun i => vote (v i)) = f := by
  funext x
  apply majority_correct
  have hs := h x
  simp only [score, sign_score, sum_sub_distrib, ← Finset.mul_sum, sum_boole, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  exact_mod_cast (sub_pos.mp hs)

theorem too_small (z : Fin m → BitString n)
    (hz : ∀ c : Candidate H, (B:ℝ) * ∑ t, score f (z t) c < m)
    {g : BooleanFunction n} (hg : H g) (a : BitString n) :
    (B:ℝ)*|correlation f z g a| < m := by
  have h₁ := hz (⟨g,hg⟩,a,false)
  have h₂ := hz (⟨g,hg⟩,a,true)
  have hp : (B:ℝ)*correlation f z g a < m := by
    simpa [score,vote,Variant,correlation] using h₁
  have hn : (B:ℝ)*(-correlation f z g a) < m := by
    simpa [score,vote,Variant,correlation,sign_flip,mul_neg,sum_neg_distrib] using h₂
  rcases le_total 0 (correlation f z g a) with h|h
  · rwa [abs_of_nonneg h]
  rwa [abs_of_nonpos h]

theorem candidate_bound [Fintype {g // H g}] (hH : Fintype.card {g // H g} ≤ 2^q) :
    Fintype.card (Candidate H) ≤ 2^(q+n+1) := by
  simp only [Candidate,Fintype.card_prod,rows,Fintype.card_bool,pow_succ,pow_add,mul_assoc]
  exact Nat.mul_le_mul_right _ hH

theorem fixed_threshold [Fintype {g // H g}] (hH : Fintype.card {g // H g} ≤ 2^q)
    (hB : 0 < B) (hr : Resolves n B k) (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      Detects k (tests n B q) f H := by
  have hA (x : BitString n) (c : Candidate H) : |score f x c| ≤ 1 := by
    simp [score,abs_mul,sign_abs]
  rcases Game.alternative hA hB (rows n).le (candidate_bound hH) with ⟨v,hv⟩|⟨z,hz⟩
  · exact Or.inl ⟨v,correct v hv⟩
  exact Or.inr ⟨z,fun g hg => contrast hr hB (too_small z hz hg)⟩

theorem empirical_alternative [Fintype {g // H g}] (hH : Fintype.card {g // H g} ≤ 2^q)
    (hB : 0 < B) (hr : Resolves n B k) (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      Separates k (tests n B q) f H :=
  (fixed_threshold hH hB hr f).imp_right Detects.separates

/-- The two bounds can be used with different notions of cost.
This is a sufficient budget on the majority side of the dichotomy. -/
def reconstruction (n B s : ℕ) :=
  Game.samples B n * (s+n+1) + (9*(Game.samples B n - 1)+1)

end QGCT.Moments
