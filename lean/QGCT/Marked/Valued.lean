module

public import QGCT.Marked.Scale

/-!
# Propagation of nonarchimedean bounds through a unitary recurrence

A dimension D device cannot attain a new valuation record after D/2.
This applies to every valuation of the complex numbers, without any
compatibility condition for conjugation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {W : Type*} [Fintype W] [DecidableEq W] {n L : ℕ} {U : Matrix W W ℂ}
  {v : W → ℂ} {m : ℕ → ℝ}

theorem Matches.closed (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    (P : ℂ → Prop) (h0 : P 0) (hs : ∀ {x y}, P x → P y → P (x-y))
    (hm : ∀ {z x : ℂ}, z ^ n = 1 → P x → P (z * x))
    (hb : ∀ j, j ≤ L → 2*j ≤ Fintype.card W → P (m j : ℂ)) :
    ∀ j, j ≤ L → P (m j : ℂ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hh : 2*j ≤ Fintype.card W
    · exact hb j hj hh
    obtain ⟨z,a,hz,he⟩ := amplitudes hn hu (U ^ j *ᵥ v) v 1
    have he' (t : ℕ) (ht : t ≤ 2*j) : wave univ z a t = (m (j-t + (t-j)) : ℂ) := by
      rw [he,one_mul,hv.symmetric (by omega)]
    have ho := recover_closed P h0 hs hm hn univ hz a (fun t ht hl => by
      rw [card_univ] at hl
      rw [he' t (by omega)]
      exact ih _ (by omega) (by omega))
    simpa only [he' 0 (by omega),Nat.sub_zero,Nat.zero_sub,add_zero] using ho

theorem Matches.bound (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    (V : ValuationSubring ℂ) (b : V.ValueGroup)
    (hb : ∀ j, j ≤ L → 2*j ≤ Fintype.card W → V.valuation (m j : ℂ) ≤ b) :
    ∀ j, j ≤ L → V.valuation (m j : ℂ) ≤ b := by
  apply hv.closed hn hu (fun x => V.valuation x ≤ b) (by rw [map_zero]; exact zero_le)
    (fun hx hy => V.valuation.map_sub_le hx hy) _ hb
  intro z x hz hx
  have he : V.valuation z = 1 := by
    apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
    rw [← map_pow,hz,map_one,one_pow]
  rwa [map_mul,he,one_mul]

theorem Matches.atom (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    {a : ℂ} (ha : ¬ IsIntegral ℤ a) (hm : ∀ t, t ≤ L → (m t : ℂ) = a ^ t) :
    2*L ≤ Fintype.card W := by
  obtain ⟨V,hV⟩ := outside ha
  have he := hv.bound hn hu V (V.valuation a ^ (Fintype.card W / 2)) (fun j hj hd => by
    rw [hm j hj,map_pow]
    exact pow_le_pow_right₀ hV.le (by omega)) L le_rfl
  rw [hm L le_rfl,map_pow,pow_le_pow_iff_right₀ hV] at he
  omega

end QGCT.Marked
