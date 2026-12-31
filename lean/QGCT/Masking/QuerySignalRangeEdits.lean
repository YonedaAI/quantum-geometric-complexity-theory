module

public import QGCT.Masking.QuerySignalSight

/-!
# Uniform edit balls for arbitrarily high powers
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

theorem balanced_near (h : Near f g c d ε) : Near (balance f) (balance g) c d ε := by
  intro xs
  obtain ⟨a,ha,he⟩ := Mixed.balance_factor xs
  have hh (u : BooleanFunction n) :
      normalized (balance u) xs = (a/2)*normalized u (rest ∘ xs) := by
    rw [normalized,normalized,he,pow_succ]
    ring
  rw [hh,hh,mul_pow,mul_pow,← mul_sub,abs_mul,abs_pow]
  have hu : |a/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)).trans (h _)

theorem empty_range (hf : Noise.edits f (emptyTable n) ≤ k)
    (hq : 4*d*k ≤ q) (xs : Fin d → BitString n) :
    1-(q:ℝ)/2^(n+1) ≤ normalized f xs ∧ normalized f xs ≤ 1 := by
  have hu := Mixed.raw_edits f (emptyTable n) xs
  have hh : moment (emptyTable n) xs = 2^n := by simp [emptyTable,moment,sign,BitString]
  rw [hh] at hu
  have hw : 2*(d:ℝ)*Noise.edits f (emptyTable n) ≤ (q:ℝ)/2 := by
    have hv : 4*d*Noise.edits f (emptyTable n) ≤ q := (Nat.mul_le_mul_left _ hf).trans hq
    have hx : (4:ℝ)*d*Noise.edits f (emptyTable n) ≤ q := by exact_mod_cast hv
    linarith only [hx]
  constructor
  · rw [normalized,pow_succ',← div_div,le_div_iff₀ (by positivity),sub_mul,one_mul,
      div_mul_cancel₀ _ (by positivity)]
    linarith only [(abs_le.mp hu).1,hw]
  rw [normalized,div_le_iff₀ (by positivity),one_mul]
  exact (le_abs_self _).trans (absolute_moment _ _)

theorem empty_close (hf : Noise.edits f (emptyTable n) ≤ k)
    (hg : Noise.edits g (emptyTable n) ≤ k) (hq : 4*d*k ≤ q) (hl : q ≤ 2^(n+1))
    (he : 1-ε ≤ (1-(q:ℝ)/2^(n+1))^c) : Near f g c d ε := by
  intro xs
  have hu : 0 ≤ 1-(q:ℝ)/2^(n+1) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hl
  have hh (u : BooleanFunction n) (hs : Noise.edits u (emptyTable n) ≤ k) :
      1-ε ≤ normalized u xs ^ c ∧ normalized u xs ^ c ≤ 1 := by
    obtain ⟨hx,hy⟩ := empty_range hs hq xs
    exact ⟨he.trans (pow_le_pow_left₀ hu hx _),pow_le_one₀ (hu.trans hx) hy⟩
  rw [abs_le]
  constructor <;> linarith only [hh f hf,hh g hg]

def EvenCap (W : Schedule) := ∃ D, PolynomiallyBounded D ∧
  ∀ᶠ n in atTop, ∀ t ≥ 1, ∀ c, c+1 ∈ W n (2*t) → 2*t ≤ D n

theorem balanced_reads (hf : Noise.edits f (emptyTable n) ≤ k)
    (hg : Noise.edits g (emptyTable n) ≤ k)
    (hp : ∀ t ≥ 1, ∀ c, c+1 ∈ W (n+1) (2*t) → 2*t ≤ s)
    (he : ∀ d, ∀ c ∈ W (n+1) d, 0 ≤ E₀ (n+1) d c)
    (hq : 4*s*k ≤ allowance W E₀ 0 (n+1)) :
    ReadsAt W E₀ (n+1) (balance f) (balance g) := by
  intro d c hc
  have hh := he _ _ hc
  cases c with
  | zero => intro xs; simpa only [pow_zero,sub_self,abs_zero] using hh
  | succ c =>
    rcases Nat.even_or_odd d with he'|ho
    · obtain ⟨t,ht⟩ := he'
      rw [← two_mul] at ht
      subst d
      rcases Nat.eq_zero_or_pos t with rfl|ht'
      · intro xs; simpa [normalized,moment] using hh
      apply balanced_near
      exact empty_close hf hg ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
        (hp t ht' c hc))).trans hq) allowance_le (permitted_allowance he t ht' c hc)
    intro xs
    simpa only [normalized,Noise.balanced_odd _ ho,sub_self,abs_zero] using hh

end Coherent.Quotients.Fusion

end QGCT.Masking
