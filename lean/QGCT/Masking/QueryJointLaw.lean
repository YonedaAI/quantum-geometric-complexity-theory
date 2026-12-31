module

public import QGCT.Masking.QueryJointUnion

/-!
# A common counterexample for independently scaled measurements

A small fixed exponential allowance on the oscillating part of the
interpolation family absorbs all tests at once. Membership in a
union of orders only requires one usable measurement at each width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Joint

open Magnitude (Tests Signed Enough Preserves)
open Mixed (Schedule Band pair)

variable {M N T : Tests} {U V : ℕ → Set ℕ} {A : ℕ → ℕ → Set ℕ}
    {j d n c : ℕ} {a b : ℝ}

open QGCT.Voting

theorem Tolerates.necessary (h : Tolerates U M)
    (hp : Magnitude.Preserves M size ∨ Magnitude.Preserves M batchSize) : Enough U := by
  obtain ⟨a,ha,D,hd,hD⟩ := h
  have hs : 1 < Real.sqrt a := (Real.lt_sqrt zero_le_one).mpr (by rwa [one_pow])
  obtain ⟨P,hP,hu⟩ := Mixed.amplitude_bound hd hs
  rw [Real.sq_sqrt (by positivity)] at hu
  let t := Magnitude.depth U
  let m n := Mixed.hidden n (t n) P
  choose f g he hb hg hf using fun n => Mixed.width hP n (D n) (U n)
  have hh : ∀ᶠ n in atTop, M n (f n) (g n) := by
    filter_upwards [hD,hu] with n hn hm
    exact hn _ _ (he n) (band_mono (hb n) le_rfl (hm _ (Mixed.fits n (t n) P)))
  have hG : PolynomiallyBounded (fun n => size (g n)) := (Mixed.budget_poly hd).1.mono_of_le hg
  have hF : PolynomiallyBounded (fun n => batchSize (f n)) := by
    rcases hp with hp|hp
    · exact batch_poly_of_size ((hp f g hh).mpr hG)
    exact (hp f g hh).mpr (batch_poly_of_size hG)
  have hM : PolynomiallyBounded (fun n => 2^m n) := (classExponent_poly hF).mono_of_le hf
  apply (scale_iff_bigO t).mp
  exact (show PolynomiallyBounded (fun n => ((2^m n)^P * 2^P)^2 * 4)
    by fun_prop).mono_of_le fun n => Mixed.hidden_le hP n (t n)

theorem Transfers.sufficient (h : Transfers U M) (hu : Enough U) : Cycles.Both M := by
  obtain ⟨K,hK,he⟩ := Magnitude.enough_iff.mp hu
  rw [Cycles.both_iff]
  intro f g hm
  exact h K hK f g ((he.and hm).mono fun _ hh => Or.inr hh)

theorem Criterion.sharp (h : Criterion U M) :
    (Magnitude.Preserves M size ↔ Enough U) ∧ (Magnitude.Preserves M batchSize ↔ Enough U) :=
  ⟨⟨fun hp => h.lower.necessary (.inl hp),fun hu => (h.upper.sufficient hu).1⟩,
   ⟨fun hp => h.lower.necessary (.inr hp),fun hu => (h.upper.sufficient hu).2⟩⟩

theorem tail (hb : 0 < b) (he : b^2 < 2^(j+2)) :
    ∃ a : ℝ, 1 < a ∧ ∀ {n D : ℕ} {f g : BooleanFunction n},
      Band f g D (a^n) → ∀ d ≤ D, ∀ c > j, ∀ xs : Fin d → BitString n,
        |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ 1/b^n := by
  obtain ⟨a,ha,h₁,h₂⟩ := Mixed.rate hb he
  refine ⟨a^2,one_lt_pow₀ ha (by decide),?_⟩
  intro n D f g h d hd c hc xs
  apply h.approx hd hb (by positivity) _ _ hc xs
  · rw [Oscillation.scale,one_mul]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  rw [Oscillation.scale,one_mul,← pow_mul _ n (j+2),mul_comm n (j+2),pow_mul,
    ← pow_mul _ n (j+1),mul_comm n (j+1),pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₂ _

theorem high {W : Schedule} (h : Mixed.Compatible W b M) (hb : 0 < b) :
    Tolerates (Mixed.admitted W b) M := by
  obtain ⟨j,hj,he⟩ := Mixed.cutoff b
  obtain ⟨u,hu,ht⟩ := Mixed.margin hj
  have hu' := hb.trans hu
  obtain ⟨a,ha,hh⟩ := tail hu' ht
  obtain ⟨D,hD,hd⟩ := h.capped
  refine ⟨a,ha,D,hD,?_⟩
  filter_upwards [h.tolerates u hu,hd] with n hn hm
  intro f g hs hband
  apply hn _ _ hs
  intro d c hc xs
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · rw [pow_zero,pow_zero,sub_self,abs_zero,zero_div]
    positivity
  rcases le_or_gt c j with hl|hl
  · rw [hs d ⟨c,hc,hp,(he c hp).mp hl⟩ xs,sub_self,abs_zero,zero_div]
    positivity
  exact hh hband d (hm _ _ hc hp (lt_of_not_ge fun hh => hl.not_ge ((he c hp).mpr hh))) c hl xs

end Coherent.Joint

end QGCT.Masking
