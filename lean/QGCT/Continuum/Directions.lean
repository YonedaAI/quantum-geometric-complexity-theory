module

public import QGCT.Continuum.Powers

/-!
# A closed real space of accessible infinitesimal generators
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

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  {u v : ℕ → E} {X Y : E} {s : ℝ}

local instance : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E

structure Stable (H : Submonoid E) : Prop where
  closed : IsClosed (H : Set E)
  bound : ∀ x ∈ H, ‖x‖ ≤ 1
  reverse : ∀ x ∈ H, ∃ y ∈ H, y * x = 1

def Access (H : Submonoid E) (X : E) := ∀ s : ℝ, exp (s • X) ∈ H

variable {H : Submonoid E}

theorem Stable.generate (h : Stable H) (hu : ∀ n, u n ∈ H) (hv : Velocity u X) :
    Access H X := by
  have hp (r : ℝ) (hr : 0 ≤ r) : exp (r • X) ∈ H :=
    h.closed.mem_of_tendsto (hv.integrate (fun n => h.bound _ (hu n)) hr)
      (Eventually.of_forall fun n => H.pow_mem (hu n) _)
  intro r
  rcases le_total 0 r with hr|hr
  · exact hp r hr
  obtain ⟨Y,hy,hY⟩ := h.reverse _ (hp (-r) (neg_nonneg.mpr hr))
  rw [neg_smul] at hY
  have he : exp (-(r • X)) * exp (r • X) = 1 := by
    rw [← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]
  have he' : exp (r • X) = Y := by
    calc
      _ = Y * exp (-(r • X)) * exp (r • X) := by rw [hY,one_mul]
      _ = _ := by rw [mul_assoc,he,mul_one]
  rwa [he']

omit [CompleteSpace E] in
theorem Access.smul (h : Access H X) (r : ℝ) : Access H (r • X) := by
  intro s
  rw [smul_smul]
  exact h _

theorem Access.add (h : Access H X) (hY : Access H Y) (hs : Stable H) :
    Access H (X+Y) :=
  hs.generate (fun _ => H.mul_mem (h _) (hY _)) ((flow_velocity X).mul (flow_velocity Y))

theorem Access.conjugate (h : Access H X) (hs : Stable H) {A B : E}
    (ha : A ∈ H) (hb : B ∈ H) (he : A*B = 1) :
    Access H (A*X*B) :=
  hs.generate (fun _ => H.mul_mem (H.mul_mem ha (h _)) hb) ((flow_velocity X).conjugate he)

theorem closed_access (h : Stable H) : IsClosed {X | Access H X} := by
  rw [show {X | Access H X} = ⋂ s : ℝ, {X | exp (s • X) ∈ H} by ext; simp [Access]]
  exact isClosed_iInter fun s => h.closed.preimage
    (exp_continuous.comp (continuous_const.smul continuous_id))

theorem Access.limit {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → E}
    (h : Stable H) (hg : ∀ n, Access H (g n)) (ht : Tendsto g l (𝓝 X)) : Access H X :=
  (closed_access h).mem_of_tendsto ht (Eventually.of_forall hg)

end QGCT.Continuum
