module

public import QGCT.Response.Series

/-!
# Locally unbounded response at every boundary point

A fixed finite set of frequencies certifies an arbitrarily large peak
in every arc of a prescribed width, simultaneously on all circles
sufficiently near the boundary. In particular the unit circle is a
natural boundary whenever the coefficients fail to be square summable.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Metric
open scoped Topology

namespace QGCT.Response

def Surges (F : ℂ → ℂ) := ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
  ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), ∀ ζ : ℂ, ‖ζ‖ = 1 →
    ∃ z : ℂ, ‖z‖ = r ∧ dist z ζ < ε ∧ B < ‖F z‖

theorem Surges.no_limit {F : ℂ → ℂ} (h : Surges F) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (L : ℂ) :
    ¬Tendsto F (𝓝[ball 0 1] ζ) (𝓝 L) := by
  intro ht
  obtain ⟨ε,hε,he⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht 1 (by norm_num)
  obtain ⟨r,hr,hb⟩ := (eventually_mem_nhdsWithin.and
    (h ε hε (‖L‖+1))).exists
  obtain ⟨z,hz,hd,hz'⟩ := hb ζ hζ
  have hm : z ∈ ball (0:ℂ) 1 := by simpa [hz] using (show r < 1 from hr)
  have hl := he hm hd
  rw [dist_eq_norm] at hl
  linarith only [hl,hz',norm_sub_norm_le (F z) L]

theorem Surges.no_extension {F : ℂ → ℂ} (h : Surges F) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {G : ℂ → ℂ} (hg : ContinuousAt G ζ) :
    ¬(F =ᶠ[𝓝[ball 0 1] ζ] G) :=
  fun he => h.no_limit hζ (G ζ) (hg.continuousWithinAt.tendsto.congr' he.symm)

theorem Surges.not_entire {F : ℂ → ℂ} (h : Surges F) : ¬Differentiable ℂ F := by
  intro hf
  exact h.no_limit (norm_one (α := ℂ)) _ (hf.continuous.continuousAt.continuousWithinAt.tendsto)

theorem short_arc {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), ∀ t ∈ Set.Icc 0 (2*h),
      dist ((r:ℂ)*phase 1 t) 1 < ε := by
  let f := fun p : ℝ × ℝ => (p.1:ℂ) * phase 1 p.2
  have hf : ContinuousAt f (1,0) := by unfold f phase; fun_prop
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hf ε he
  refine ⟨δ/3,by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℝ) hd)] with r hr
  intro t ht
  have hp : dist (r,t) ((1,0):ℝ × ℝ) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hr,?_⟩
    change dist t (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith only [ht.2,hd]
  simpa [f,phase] using h hp

variable {a : ℕ → ℂ}

theorem mass_continuous (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (fun r : ℝ => mass s (damp a r)) := by
  unfold mass damp term
  fun_prop

theorem mass_rotation {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) (s : Finset ℕ) :
    mass s (damp a (ζ*z)) = mass s (damp a z) := by
  simp [mass,damp,term,hζ]

theorem surges (ha : ∀ i, ‖a i‖ ≤ 1) (hl : ¬Summable (fun i => ‖a i‖^2)) :
    Surges (signal a) := by
  intro ε hε B
  obtain ⟨h,hh,ht⟩ := short_arc hε
  have hw : ∃ s, B^2*h^2 + 8 < mass s a * h^2 := by
    by_contra! he
    exact hl (summable_of_sum_le (fun _ => sq_nonneg _)
      (fun s => (le_div_iff₀ (by positivity : 0 < h^2)).mpr (he s)))
  obtain ⟨s,hs⟩ := hw
  have hm : ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), B^2*h^2 + 8 < mass s (damp a r) * h^2 := by
    have hi := ((mass_continuous s a).mul (continuous_const (y := h^2))).continuousAt
      (x := (1:ℝ))
    apply hi.continuousWithinAt.tendsto.eventually
    exact lt_mem_nhds (by simpa [mass,damp,term] using hs)
  filter_upwards [ht,hm,eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r h₁ h₂ hr hr'
  intro ζ hζ
  have hp : 0 < r := hr'
  have hz : ‖ζ * (r:ℂ)‖ = r := by simp [hζ,Real.norm_eq_abs,abs_of_pos hp]
  have hn : ‖ζ * (r:ℂ)‖ < 1 := hz.trans_lt hr
  by_contra! hb
  have hc : ∀ t ∈ Set.Icc 0 (2*h), ‖signal a (ζ * r * phase 1 t)‖ ≤ B := by
    intro t ht'
    apply hb
    · rw [norm_mul,hz,norm_phase,mul_one]
    rw [mul_assoc,dist_eq_norm,← mul_sub_one,norm_mul,hζ,one_mul,← dist_eq_norm]
    exact h₁ t ht'
  have he := arc_mass ha hn hh.le hc s
  rw [mass_rotation hζ] at he
  exact h₂.not_ge he

end QGCT.Response
