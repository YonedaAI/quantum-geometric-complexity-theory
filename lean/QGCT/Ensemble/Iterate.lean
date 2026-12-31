module

public import QGCT.Ensemble.Spike

/-!
# Iteration on a fixed neighborhood with geometric error decay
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
variable {A B : Spin}

def Focus (t : I → ℝ) (i : I) (r a : ℝ) :=
  ∀ A, Special A → Can t r a (spike t i A)

theorem begin_focus (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0) :
    ∃ r > 0, Focus t i r (1/4) := by
  obtain ⟨r,hr,w,hw,hu,hc,_⟩ := starter ht hi (by norm_num : (0:ℝ) < 1/16)
  have hn : ¬Central (w i) := by rw [central_iff hu]; linarith
  have he := convert_spike ht hp hi hw hu hn equator (by simp; linarith)
  refine ⟨r,hr,?_⟩
  intro A ha
  have he' : Special (spike t i (frame 0 1) i) := spike_special _ _ equator _
  have hh : half (spike t i (frame 0 1) i) = 0 := by simp [spike]
  have h := convert_spike ht hp hi he he' (by rw [central_iff he',hh]; norm_num) ha
    (by rw [hh]; linarith [abs_le.mp (bounded ha)])
  norm_num at h
  exact h

theorem Focus.combine (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0)
    (ha : Focus t i r a) (hb : Focus t i r b) : Focus t i r (2*a*b) := by
  intro A hA
  have hn : ¬ Central (frame 0 1) := by rw [central_iff equator]; simp
  obtain ⟨X,hx,he⟩ := attainable equator hn (c := half A)
    (by rw [half_frame]; simp; exact (abs_le.mp (bounded hA)).1) (abs_le.mp (bounded hA)).2
  have h := (ha _ equator).contract ht (hb _ hx)
  rw [spike_bracket ht (ha _ equator).mem,
    show spike t i (frame 0 1) i = frame 0 1 by simp [spike]] at h
  exact switch_spike ht hp hi h (bracket_special equator hx) hA he

theorem focus (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0) :
    ∃ r > 0, ∀ a > 0, Focus t i r a := by
  obtain ⟨r,hr,h⟩ := begin_focus ht hp hi
  have step (n : ℕ) : Focus t i r ((1/2:ℝ)^n * (1/4)) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show (1/2:ℝ)^(n+1)*(1/4) = 2*(1/4)*((1/2:ℝ)^n*(1/4)) by rw [pow_succ]; ring]
      exact h.combine ht hp hi ih
  refine ⟨r,hr,?_⟩
  intro a ha A hA
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < 4*a by linarith)
    (by norm_num : (1/2:ℝ) < 1)
  refine closure_mono (s := NearWords t r ((1/2)^n*(1/4))) ?_ (step n A hA)
  exact fun _ hw => ⟨hw.1,fun j hj => (hw.2 j hj).trans (by linarith)⟩

end QGCT.Ensemble
