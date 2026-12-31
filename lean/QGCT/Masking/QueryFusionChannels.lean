module

public import QGCT.Masking.QueryFusionPower

/-!
# Classical transcripts, physical tests and local coefficients

Only the powers discarded at the adjusted precision need order bounds.
No upper bound is required on a retained order.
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

def Stable (α : ℝ) (W : Schedule) (b : ℝ) (M : Magnitude.Tests) :=
  ∀ a : ℝ, b < a → ∀ᶠ n in atTop, ∀ f g,
    Signed (Mixed.admitted W (adjust α b) n) f g → Mixed.Reads W a n f g → M n f g

theorem lower (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b) (hs : Stable α W b M)
    (hw : Mixed.high_capped W (adjust α b)) :
    Lower α (Mixed.admitted W (adjust α b)) M := by
  obtain ⟨a,ha',D,hD,v,hv,ht⟩ := tail ha hl hb hw
  refine ⟨a,ha',D,hD,?_⟩
  filter_upwards [hs v hv,ht] with n hn hh
  intro P f g he hm
  exact hn _ _ (signed he) (hh P f g he hm)

theorem entries (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.high_capped W (adjust α b)) :
    Criterion α (Mixed.admitted W (adjust α b)) (Mixed.Reads W b) := by
  refine ⟨seen ha hl hb (Eventually.of_forall ?_),lower ha hl (by linarith : 1 ≤ b) ?_ hw⟩
  · intro n f g h d c hc
    exact Cycles.Close.double (fun xs => (Cycles.normalize ..).mp (h d c hc xs))
  intro a ha
  refine Eventually.of_forall fun n f g _ h d c hc xs => (h d c hc xs).trans ?_
  have hp : 0 < b := by linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le ha.le n)

theorem transcripts (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.PrefixSmall W (adjust α b)) (ht : Mixed.Probes W b M) :
    Criterion α (Mixed.admitted (Mixed.down W) (adjust α b)) M := by
  refine ⟨seen ha hl hb ht.sees,lower ha hl (by linarith : 1 ≤ b) ?_ hw.capped⟩
  intro a ha
  have hp : 0 < b := by linarith
  obtain ⟨D,hD,hc⟩ := hw
  filter_upwards [hc,Mixed.subexp hD ((one_lt_div hp).mpr ha)] with n hn hr
  intro f g hs hh
  apply ht.high
  intro d c hu
  by_cases h : 0 < c ∧ (adjust α b)^2 < 2^(c+1)
  · exact Mixed.adaptive_bound hp (hp.trans ha)
      ((pow_le_pow_right₀ (by norm_num) (hn d c hu h.1 h.2)).trans hr) hh hu
  intro m hm P
  have he : ∀ k ≤ m, ∀ xs : Fin k → BitString n, moment f xs ^ c = moment g xs ^ c := by
    intro k hk xs
    rcases Nat.eq_zero_or_pos c with rfl|hx
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs k ⟨c,⟨d,hk.trans hm,hu⟩,hx,le_of_not_gt fun he => h ⟨hx,he⟩⟩ xs)
  rw [P.tv_zero he]
  positivity

theorem doubled (h : Mixed.PrefixSmall W b) : Mixed.high_capped (Mixed.doubled W) b := by
  apply Mixed.high_capped.doubled
  obtain ⟨D,hD,hd⟩ := h.capped
  exact ⟨D,hD,hd.mono fun _ hn d c hc => hn d c ⟨d,le_rfl,hc⟩⟩

theorem physical {L B : ℝ} (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.PrefixSmall W (adjust α b)) (hL : 2 ≤ L) (hB : 1 ≤ B) :
    Criterion α (Mixed.admitted (Mixed.doubled W) (adjust α b))
      (Mixed.coherent W (Mixed.physical L B) b) := by
  refine ⟨seen ha hl hb ((Mixed.physical_parity W hL hB).sees b),
    lower ha hl (by linarith : 1 ≤ b) ?_ (doubled hw)⟩
  intro a ha
  have hp : 0 < b := by linarith
  obtain ⟨D,hD,hc⟩ := hw
  filter_upwards [hc,Mixed.path_bound hD (by linarith : 0 ≤ L) hB
    ((one_lt_div hp).mpr ha)] with n hn hr
  intro f g hs hh t c hu E he
  by_cases h : 0 < c ∧ (adjust α b)^2 < 2^(c+1)
  · exact Mixed.coherent_bound hp (hp.trans ha) hh hu E
      (Cycles.Budget.weaken (Cycles.GateCap.bound he (zero_le_one.trans hB))
        (hr t (hn t c hu h.1 h.2)))
  have hx : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment f xs ^ c = moment g xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hx
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs d ⟨c,⟨t,hd,hu⟩,hx,le_of_not_gt fun ht => h ⟨hx,ht⟩⟩ xs)
  rw [Cycles.observed_eq E hx,sub_self,abs_zero,zero_div]
  positivity

end Coherent.Quotients.Fusion

end QGCT.Masking
