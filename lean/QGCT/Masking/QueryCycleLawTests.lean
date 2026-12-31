module

public import QGCT.Masking.QueryCycleVariation

/-!
# Comparisons of joint output laws

The schedule may specify arbitrary finite or infinite sets of cycle
counts at each observation budget. Comparisons between fixed and
fully adaptive policies use the same geometric tolerance.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

open Cycles (Fixed Adaptive Policy)

variable {n d c : ℕ} {f g : BooleanFunction n} {U : Schedule} {b : ℝ}

def fixed (U : Schedule) (b : ℝ) : Magnitude.Tests := fun n f g =>
  ∀ d, ∀ c ∈ U n d, Fixed f g c d (1/b^n)

def adaptive (U : Schedule) (b : ℝ) : Magnitude.Tests := fun n f g =>
  ∀ d, ∀ c ∈ U n d, Adaptive f g c d (1/b^n)

structure Probes (U : Schedule) (b : ℝ) (T : Magnitude.Tests) : Prop where
  low : ∀ n f g, T n f g → fixed U b n f g
  high : ∀ n f g, adaptive U b n f g → T n f g

theorem sub (h : adaptive U b n f g) : fixed U b n f g :=
  fun d c hc => (h d c hc).fixed

theorem fixed_probes (U : Schedule) (b : ℝ) : Probes U b (fixed U b) :=
  ⟨fun _ _ _ h => h,fun _ _ _ => sub⟩

theorem adaptive_probes (U : Schedule) (b : ℝ) : Probes U b (adaptive U b) :=
  ⟨fun _ _ _ => sub,fun _ _ _ h => h⟩

def down (U : Schedule) : Schedule := fun n d => {c | ∃ m ≥ d, c ∈ U n m}

theorem fixed_symm (h : fixed U b n f g) : fixed U b n g f := by
  intro d c hc m hm xs
  simpa only [Policy.tv,abs_sub_comm] using h d c hc m hm xs

theorem fixed_close (h : fixed U b n f g) (hc : c ∈ down U n d) :
    Cycles.Close f g c d (2*(2^c/b)^n) := by
  obtain ⟨m,hm,hc⟩ := hc
  have he : 2*(2^c/b)^n = 2*(1/b^n)*(2^n)^c := by
    rw [div_pow,← pow_mul,mul_comm c n,pow_mul,one_div,← inv_mul_eq_div,mul_assoc]
  rw [he]
  exact (h m c hc).close d hm

def PrefixSmall (U : Schedule) (b : ℝ) :=
  ∃ D : ℕ → ℕ, (∀ L, ∀ᶠ n in atTop, L * D n ≤ n) ∧
    ∀ᶠ n in atTop, ∀ d, ∀ c ∈ U n d, 0 < c → b^2 < 2^(c+1) → d ≤ D n

theorem small (h : ∃ D : ℕ → ℕ, (∀ L, ∀ᶠ n in atTop, L * D n ≤ n) ∧
    ∀ᶠ n in atTop, ∀ d, ∀ c ∈ U n d, d ≤ D n) : PrefixSmall U b := by
  obtain ⟨D,hd,hD⟩ := h
  exact ⟨D,hd,hD.mono fun _ hn d c hu _ _ => hn d c hu⟩

theorem subexp {D : ℕ → ℕ} (h : ∀ L, ∀ᶠ n in atTop, L * D n ≤ n)
    {a : ℝ} (ha : 1 < a) : ∀ᶠ n in atTop, (2:ℝ)^(D n) ≤ a^n := by
  obtain ⟨L,hl⟩ := pow_unbounded_of_one_lt 2 ha
  filter_upwards [h L] with n hn
  apply (pow_le_pow_left₀ (by norm_num) hl.le _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ ha.le hn

end Coherent.Mixed

end QGCT.Masking
