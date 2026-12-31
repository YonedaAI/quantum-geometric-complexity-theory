module

public import QGCT.Ensemble.Bounds

/-!
# A finite word that moves one site and tends to identity at zero
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}
variable {r a b : ℝ}

theorem active_word (ht : ∀ i, |t i| < 1) (hi : t i ≠ 0) :
    ∃ g ∈ words t, (half (g i ^ 72))^2 < 1/2 := by
  let X := tilt (π/144)
  have hx : (half (X^72))^2 < 1/2 := by
    rw [show X = tilt (π/144) from rfl,tilt_pow,half_tilt,
      show (↑(72:ℕ):ℝ)*(π/144) = π/2 by norm_num; ring,cos_pi_div_two]
    norm_num
  obtain ⟨g,hg,he⟩ := quotient ht hi X (tilt_special _)
  let O := {f : I → Spin | (half (f i ^ 72))^2 < 1/2}
  have ho : IsOpen O := isOpen_lt
    ((half_continuous.comp ((continuous_apply i).pow 72)).pow 2) continuous_const
  have hy : g ∈ O := by change (half (g i ^ 72))^2 < 1/2; rwa [he]
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp
    (show g ∈ closure (words t : Set (I → Spin)) from hg.1) O ho hy
  exact ⟨w,hw',hw⟩

theorem starter (ht : ∀ i, |t i| < 1) (hi : t i ≠ 0) (ha : 0 < a) :
    ∃ r > 0, ∃ w, Can t r a w ∧ Special (w i) ∧ (half (w i))^2 < 1/2 ∧
      ∀ j, t j = t i → w j = w i := by
  obtain ⟨g,hg,he⟩ := active_word ht hi
  obtain ⟨W,hw,hz,hh⟩ := extension hg
  have h : Continuous (fun x => W x ^ 72) := hw.pow _
  obtain ⟨r,hr,hm⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) a ha
  have hu := phase_bound (ht i) (single (word_mem hg) i)
  refine ⟨r,hr,g^72,subset_closure ⟨(words t).pow_mem hg _,?_⟩,?_,?_,
    fun j hj => together (word_mem ((words t).pow_mem hg 72)) hj⟩
  · intro j hj
    have hp := hm (x := t j) (by simpa [Real.dist_eq] using hj)
    simp only [dist_eq_norm,zero_exponent hz] at hp
    rw [Pi.pow_apply,hh]
    exact hp.le
  · rw [Pi.pow_apply]
    refine ⟨repeat_unitary hu.1 _,?_⟩
    rw [det_pow,show (72:ℕ) = 6*12 from rfl,pow_mul,hu.2,one_pow]
  rwa [Pi.pow_apply]

end QGCT.Ensemble
