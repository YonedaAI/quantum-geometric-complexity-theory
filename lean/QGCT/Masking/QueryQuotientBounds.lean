module

public import QGCT.Masking.QueryQuotientNoise

/-!
# Two independent precision constraints for structural transfer

The ambient cube controls the sensitivity to single edits. The
quotient cube controls the extra loss from taking powers. Both
bounds are necessary up to polynomial factors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

open QGCT.Voting

variable {P S : ℕ → ℕ} {U : ℕ → Set ℕ} {L : Tests N}

def Both (M N : ℕ → ℕ) (r : ℕ) (L : Tests N) :=
  Preserves size M N r L ∧ Preserves batchSize M N r L

theorem sufficient {A : ℝ} (hc : 0 < c) (hu : Magnitude.Enough U) (hn : PolynomiallyBounded N)
    (hm : LinearWidth M) (hw : Wide M) (hl : ∀ j, M j ≤ N j)
    (he : ∀ᶠ j in atTop, 0 ≤ e j ∧ e j*2^(N j) < 2 ∧ e j^2*((2:ℝ)^(M j))^(c+1) ≤ A)
    (r : ℕ) : Both M N r (Reads N U c e) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨s,hs⟩ := exists_nat_gt (64*|A| + 1)
  have hp : Precision M (c+1) e := by
    refine ⟨s,?_,?_⟩
    · exact_mod_cast (show (0:ℝ)<s by linarith only [hs,abs_nonneg A])
    filter_upwards [he,hw.growth (show PolynomiallyBounded (fun _ => s) by fun_prop)
      (by norm_num : (1:ℝ)<2)] with j hj hh
    exact ⟨by exact_mod_cast hh,hj.1,(mul_le_mul_of_nonneg_left hj.2.2 (by norm_num : (0:ℝ)≤64)).trans_lt
      (by linarith only [hs,le_abs_self A])⟩
  have ht : ∀ᶠ j in atTop, Allows (N j) (e j) := he.mono fun _ hh => .inl hh.2.1
  exact ⟨(core hm hp).1.ambient gate hn hm.poly hl hu ht r,
    (core hm hp).2.ambient price hn hm.poly hl hu ht r⟩

theorem Keeps.compressed (h : Keeps M N r (Reads N U c e)) (hm : PolynomiallyBounded M)
    (hn : PolynomiallyBounded N) (hl : ∀ j, M j ≤ N j) :
    Restricted M (Reads M U c e) := by
  let P j := N j - M j
  have hp : PolynomiallyBounded P := hn.mono_of_le fun _ => Nat.sub_le ..
  apply drop (r := r) hm hp
  have hh : (fun j => M j + P j) = N := funext fun j => Nat.add_sub_of_le (hl j)
  rw [hh]
  exact h

theorem necessary (h : Keeps M N r (Reads N U c e)) (hc : 0 < c)
    (hn : PolynomiallyBounded N) (hw : Wide M) (hl : ∀ j, M j ≤ N j)
    (hu : Cycles.Envelope U) (he : ∀ᶠ j in atTop, 0 ≤ e j) :
    Magnitude.Enough U ∧ ∃ H, PolynomiallyBounded H ∧ ∀ᶠ j in atTop,
      e j*2^(N j) < H j ∧ e j^2*((2:ℝ)^(M j))^(c+1) < H j := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hm := hn.mono_of_le hl
  have hh := h.compressed hm hn hl
  obtain ⟨A,hA,ha⟩ := h.noise hu hn (hw.mono hl) hl he
  obtain ⟨B,hB,hb⟩ := hh.precision hu hm hw he
  refine ⟨hh.order hm hw he,fun j => A j+B j,by fun_prop,?_⟩
  filter_upwards [ha,hb] with j hj hh
  rw [Nat.cast_add]
  exact ⟨lt_add_of_lt_of_nonneg hj (by positivity),lt_add_of_nonneg_of_lt (by positivity) hh⟩

variable {b : ℝ}

def observation (N : ℕ → ℕ) (U : ℕ → Set ℕ) (c : ℕ) (b : ℝ) :=
  Reads N U c (fun j => 1/b^(N j))

theorem ambient_rate (h : Keeps M N r (observation N U c b)) (hc : 0 < c) (hb : 0 < b)
    (hn : PolynomiallyBounded N) (hw : Wide M) (hl : ∀ j, M j ≤ N j)
    (hu : Cycles.Envelope U) : 2 ≤ b := by
  obtain ⟨_,H,hH,hh⟩ := necessary h hc hn hw hl hu (Eventually.of_forall fun _ => by positivity)
  by_contra! hb'
  obtain ⟨j,hj,hj'⟩ := (hh.and ((hw.mono hl).growth hH ((one_lt_div hb).mpr hb'))).exists
  rw [div_pow,← inv_mul_eq_div,← one_div] at hj'
  exact hj.1.not_ge hj'

end Coherent.Quotients

end QGCT.Masking
