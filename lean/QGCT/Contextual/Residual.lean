module

public import QGCT.Contextual.Trace

/-!
# Removing a common, approximately contained space

If W is approximately contained in P, project its range through P and
subtract the resulting orthogonal projection. The remainder has exactly
the rank difference, and it is orthogonal to W on the nose. This step
allows trace comparisons even when the common component is enormous.
-/

@[expose] public section
noncomputable section
open Module

namespace QGCT.Contextual

open Angles

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {P W : End 𝕜 H}

def imageMap (W P : End 𝕜 H) : LinearMap.range W →ₗ[𝕜] H :=
  P.comp (LinearMap.range W).subtype

def core (W P : End 𝕜 H) : End 𝕜 H :=
  (LinearMap.range (imageMap W P)).starProjection

def rem (W P : End 𝕜 H) := P - core W P

theorem core_proj (W P : End 𝕜 H) : (core W P).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

theorem core_range (W P : End 𝕜 H) :
    LinearMap.range (core W P) = LinearMap.range (imageMap W P) :=
  Submodule.range_starProjection _

theorem core_le (W P : End 𝕜 H) : LinearMap.range (core W P) ≤ LinearMap.range P := by
  rw [core_range]
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_range_self _ v.val

theorem rem_proj (W : End 𝕜 H) (hp : P.IsSymmetricProjection) :
    (rem W P).IsSymmetricProjection :=
  (core_proj W P).sub_of_range_le_range hp (core_le W P)

theorem rem_le (W P : End 𝕜 H) : LinearMap.range (rem W P) ≤ LinearMap.range P := by
  rintro _ ⟨x, rfl⟩
  exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
    (core_le W P (LinearMap.mem_range_self _ _))

theorem core_comp (W : End 𝕜 H) (hp : P.IsSymmetricProjection) (x : H) :
    core W P (P x) = core W P x := by
  apply ext_inner_right 𝕜
  intro y
  rw [(core_proj W P).isSymmetric, (core_proj W P).isSymmetric, hp.isSymmetric,
    fixed hp (core_le W P (LinearMap.mem_range_self _ y))]

theorem core_rem (W : End 𝕜 H) (hp : P.IsSymmetricProjection) (x : H) :
    core W P (rem W P x) = 0 := by
  rw [rem, LinearMap.sub_apply, map_sub, core_comp W hp, fixed (core_proj W P)
    (LinearMap.mem_range_self _ _), sub_self]

theorem core_eq (hp : P.IsSymmetricProjection) {w : H} (hw : w ∈ LinearMap.range W) :
    core W P w = P w := by
  rw [← core_comp W hp]
  apply fixed (core_proj W P)
  rw [core_range]
  exact ⟨⟨w,hw⟩,rfl⟩

theorem rem_ortho (hp : P.IsSymmetricProjection) (hw : W.IsSymmetricProjection) (x : H) :
    W (rem W P x) = 0 := by
  apply ext_inner_right 𝕜
  intro y
  rw [hw.isSymmetric, (rem_proj W hp).isSymmetric, rem, LinearMap.sub_apply,
    core_eq hp (LinearMap.mem_range_self W y), sub_self, inner_zero_right, inner_zero_left]

theorem core_pythagoras (W : End 𝕜 H) (hp : P.IsSymmetricProjection) (x : H) :
    ‖rem W P x‖^2 + ‖core W P x‖^2 = ‖P x‖^2 := by
  have h := pythagoras (core_proj W P) (P x)
  rw [core_comp W hp] at h
  exact h

/-- A uniform half-angle bound on the common space. -/
def Near (W P : End 𝕜 H) : Prop :=
  ∀ x ∈ LinearMap.range W, ‖x - P x‖ ≤ (1/2 : ℝ) * ‖x‖

variable (h : Near W P)

include h

omit [FiniteDimensional 𝕜 H] in
theorem image_inj : Function.Injective (imageMap W P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  by_contra hn
  exact nonzero (by norm_num : (1/2 : ℝ) < 1) (h x x.property) hn hx

theorem core_rank :
    finrank 𝕜 (LinearMap.range W) = finrank 𝕜 (LinearMap.range (core W P)) := by
  rw [core_range, LinearMap.finrank_range_of_inj (image_inj h)]

theorem rem_trace (hw : W.IsSymmetricProjection) :
    tr (rem W P) = tr P - tr W := by
  rw [rem, tr_sub, tr_proj (core_proj W P), ← core_rank h, tr_proj hw]

theorem core_small (hp : P.IsSymmetricProjection) (hw : W.IsSymmetricProjection)
    {y : H} (hy : W y = 0) : ‖core W P y‖ ≤ (1/2 : ℝ)*‖y‖ := by
  have hn : Near W (core W P) := by
    intro w h'
    rw [core_eq hp h']
    exact h w h'
  apply on_kernel hw (core_proj W P) (by norm_num) _ hy
  intro v hv
  exact reverse_gap hw (core_proj W P) (by norm_num) (by norm_num) hn (core_rank h) hv

theorem retain (hp : P.IsSymmetricProjection) (hw : W.IsSymmetricProjection)
    {y : H} (hy : W y = 0) (hy' : ‖y-P y‖ ≤ (1/2:ℝ)*‖y‖) :
    (2/3:ℝ)*‖y‖^2 ≤ ‖rem W P y‖^2 := by
  have hk : W (y - rem W P y) = 0 := by rw [map_sub, hy, rem_ortho hp hw, sub_self]
  have hs := core_small h hp hw hk
  rw [map_sub, core_rem W hp, sub_zero] at hs
  linarith only [projected_sq hp hy', core_pythagoras W hp y,
    pow_le_pow_left₀ (norm_nonneg _) hs 2, pythagoras (rem_proj W hp) y]

end QGCT.Contextual
