module

public import QGCT.Continuum.Decay

/-!
# Uniform estimates including both exceptional endpoints
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

theorem mix_continuous : Continuous mix := by unfold mix; fun_prop

theorem x_continuous (n : ℕ) : Continuous (x n) := by
  unfold x b
  exact ((((W n).continuous.matrix_elem 0 1).norm).pow 2)

def intensity (n : ℕ) : Profile := ⟨x n,x_continuous n⟩

def envelope : Profile := ⟨mix,mix_continuous⟩

def scaled (n : ℕ) : Profile :=
  ⟨fun t => (n:ℝ)*x n t*mix t,(continuous_const.mul (x_continuous n)).mul mix_continuous⟩

theorem decay : Tendsto intensity atTop (𝓝 0) := by
  apply ContinuousMap.tendsto_of_antitone_of_pointwise
  · exact fun _ _ hn t => x_falls t hn
  exact pointwise_zero

theorem scaled_limit : Tendsto scaled atTop (𝓝 envelope) := by
  apply ContinuousMap.tendsto_of_monotone_of_pointwise
  · exact fun _ _ hn t => mul_le_mul_of_nonneg_right (normalized_increases t hn) (mix_nonneg t)
  intro t
  change Tendsto (fun n : ℕ => (n:ℝ)*x n t*mix t) atTop (𝓝 (mix t))
  by_cases h : mix t = 0
  · simp [h]
  simpa using (universal h).mul_const (mix t)

abbrev track (t : Site) := (atTop : Filter ℕ) ×ˢ 𝓝 t

theorem along {E : Type*} [UniformSpace E] {u : ℕ → C(Site,E)} {f : C(Site,E)}
    (h : ∀ t, Tendsto (fun q : ℕ × Site => u q.1 q.2) (track t) (𝓝 (f t))) :
    Tendsto u atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  exact ((f.continuous.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds (h t)).mono_right
    (nhds_le_uniformity _)

theorem x_joint (t : Site) :
    Tendsto (fun q : ℕ × Site => x q.1 q.2) (track t) (𝓝 0) :=
  (decay.comp tendsto_fst).eval tendsto_snd

theorem scaled_joint (t : Site) :
    Tendsto (fun q : ℕ × Site => (q.1:ℝ)*x q.1 q.2*mix q.2) (track t) (𝓝 (mix t)) :=
  (scaled_limit.comp tendsto_fst).eval tendsto_snd

theorem b_joint (t : Site) :
    Tendsto (fun q : ℕ × Site => b (q.1+1) q.2) (track t) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hx : Tendsto (fun q : ℕ × Site => x (q.1+1) q.2) (track t) (𝓝 0) :=
    ((decay.comp (tendsto_add_atTop_nat 1)).comp tendsto_fst).eval tendsto_snd
  simpa only [x,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hx.sqrt

end QGCT.Continuum
