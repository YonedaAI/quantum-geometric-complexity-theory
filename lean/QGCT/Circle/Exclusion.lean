module

public import QGCT.Circle.Truncation

/-!
# Uniform exclusion of exponentially small prefixes

Fix a disk strictly inside the unit circle. At all sufficiently large
degrees, a nodal polynomial obeying the discriminant condition cannot
have a truncation of length at least one third its degree vanish there.
In fact an exponentially small residual is impossible.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Filter Topology

theorem constants {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ (m : ℕ) (b : ℝ), 0 < m ∧ 1 < b ∧ b ^ (6*m) * s < (1-s^m)^3 := by
  have h : Tendsto (fun m : ℕ => (1-s^m)^3) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero,one_pow] using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs hs')).pow 3
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop 0).and (h.eventually_const_lt hs')).exists
  have ht : Tendsto (fun b : ℝ => b^(6*m)*s) (𝓝[>] 1) (𝓝 s) := by
    simpa using (((tendsto_id : Tendsto (fun b : ℝ => b) (𝓝 1) (𝓝 1)).pow (6*m)).mul_const s).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  obtain ⟨b,hb,hb'⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually_lt_const he)).exists
  exact ⟨m,b,hm,hb,hb'⟩

theorem exclude (d : ℕ) {s E : ℝ} (hs : 0 < s) (hs' : s < 1) (hE : 0 ≤ E) :
    ∃ b : ℝ, 1 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → Spread d z →
      (∀ u : ℂ, ‖u‖ = 1 → mass z u ≤ b ^ n) ∧
      ∀ (L : ℕ), n ≤ 3*L → ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ s →
        E * b ^ n * s ^ L < ‖prefixValue z L w‖ := by
  obtain ⟨m,b,hm,hb,hbc⟩ := constants hs.le hs'
  have hb0 := zero_lt_one.trans hb
  refine ⟨b,hb,?_⟩
  filter_upwards [height hb d,poly hb 1 (2+E),eventually_ge_atTop 1] with n hh hp hn
  intro z hz hd
  have hh' := hh z hz hd
  refine ⟨hh',?_⟩
  intro L hL w hw hws
  by_contra! he
  have hi := inside (hws.trans hs'.le) (pow_nonneg hb0.le _) hh' hz hw hm hE hws he
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnB : (n+1+E : ℝ) ≤ b ^ n := by
    rw [pow_one] at hp
    nlinarith
  have ha : 0 ≤ 1-s^m := sub_nonneg.mpr (pow_le_one₀ hs.le hs'.le)
  have hb' : 1-s^m ≤ 1-‖w‖^m := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg w) hws _) _
  have hq : (1-s^m)^(3*L) ≤ (b ^ (6*m) * s) ^ L := by
    calc
      _ ≤ (1-s^m)^n := pow_le_pow_of_le_one ha (by simp [pow_nonneg hs.le m]) hL
      _ ≤ (1-‖w‖^m)^n := pow_le_pow_left₀ ha hb' _
      _ ≤ _ := hi
      _ ≤ (b^n * b^n)^m * s^L := by gcongr
      _ ≤ _ := by
        rw [mul_pow (b ^ (6*m)),← pow_add,← pow_mul,← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le (by nlinarith)) (by positivity)
  rw [pow_mul] at hq
  exact (pow_lt_pow_left₀ hbc (by positivity) (by omega : L ≠ 0)).not_ge hq

theorem no_prefix (d : ℕ) {w : ℂ} (hw : w ≠ 0) (hr : ‖w‖ < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ n, n ≤ 3*L → ∀ z : Fin n → ℂ,
      (∀ i, ‖z i‖ = 1) → Spread d z → prefixValue z L w ≠ 0 := by
  obtain ⟨_,_,h⟩ := exclude d (norm_pos_iff.mpr hw) hr (le_refl (0 : ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with L hL
  intro n hn z hz hd he
  have hh := (hN n (hL.trans (prefix_long hz hr he)) z hz hd).2 L hn w hw le_rfl
  simp [he] at hh

end QGCT.Circle
