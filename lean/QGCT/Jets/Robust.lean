module

public import QGCT.Jets.Certificate

/-!
# Finite precision for simultaneous polynomial tests

Both the truncation error and an additional instrument error are
allowed. The common precision is existential and depends on the signal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets


namespace Index

def step (M : ℕ) : ℝ := (1/2 : ℝ)^M

theorem positive_step (M : ℕ) : 0 < step M := by unfold step; positivity

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem tolerant {F : (ℕ → ℝ) → ℝ} (h : Continuous F) {u : ℕ → ℝ} (hu : F u ≠ 0) :
    ∀ᶠ M in atTop, ∀ v : ℕ → ℝ, (∀ j ≤ M, |v j - u j| ≤ 2 * step M) →
      step M < |F v| := by
  suffices hM : ∃ M, ∀ v : ℕ → ℝ, (∀ j ≤ M, |v j - u j| ≤ 2 * step M) →
      step M < |F v| by
    obtain ⟨M,hM⟩ := hM
    filter_upwards [eventually_ge_atTop M] with K hK
    have hs : step K ≤ step M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
    exact fun v hv => hs.trans_lt (hM v fun j hj =>
      (hv j (hj.trans hK)).trans (by gcongr))
  by_contra! hn
  choose v hv he using hn
  have ht : Tendsto v atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_iff_dist_tendsto_zero.mpr ?_
    have hlim := step_zero.const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop j] with M hM
    simpa [Real.dist_eq] using hv M j hM
  have hz : Tendsto (fun M => |F (v M)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) he step_zero
  exact (abs_pos.mpr hu).ne' (tendsto_nhds_unique (h.continuousAt.tendsto.comp ht).abs hz)

def Robust (u : ℕ → ℝ) :=
  ∀ {d : ℕ} (q : Fin d → Rule), LinearIndependent ℝ q → ∀ N,
    ∃ t : Fin d → ℕ, (∀ j, N ≤ t j) ∧
      ∀ᶠ M in atTop, ∀ v : ℕ → ℝ, (∀ j ≤ M, |v j - u j| ≤ 2 * step M) →
        step M < |inspection q t v|

theorem robust_iff (u : ℕ → ℝ) : Robust u ↔ ¬Indexed u := by
  constructor
  · rintro h ⟨q,hq,he⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    have hi : LinearIndependent ℝ (fun _ : Fin 1 => q) :=
      .of_subsingleton (v := fun _ : Fin 1 => q) 0 hq
    obtain ⟨t,ht,hprec⟩ := h _ hi N
    obtain ⟨M,hM⟩ := hprec.exists
    have hn := hM u (fun _ _ => by
      rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) (positive_step _).le)
    simp [inspection,hN _ (ht 0)] at hn
    exact (positive_step _).not_gt hn
  intro hu _ q hq N
  obtain ⟨t,ht,hdet⟩ := square hu hq N
  exact ⟨t,ht,tolerant (continuous_inspection q t) hdet⟩

end Index
end QGCT.Jets
