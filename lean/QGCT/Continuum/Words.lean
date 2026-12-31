module

public import QGCT.Continuum.Classification
public import QGCT.Control.Uses

/-!
# A uniform two-gate word theorem with the quantifiers explicit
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

def sequence (w : List Bool) : Board := (w.map (fun b => if b then B else D)).prod

theorem sequence_mem (w : List Bool) : sequence w ∈ programs := by
  induction w with
  | nil => exact programs.one_mem
  | cons b w ih =>
    cases b
    · exact programs.mul_mem motion ih
    exact programs.mul_mem mirror ih

theorem execute (w : List Bool) (t : Site) : sequence w t = run t.val w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Control.cons,← ih]
    cases b <;> rfl

theorem actual {X : Board} (hx : X ∈ programs) : ∃ w, X = sequence w := by
  unfold programs at hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · exact ⟨[false],by simp [sequence]⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨[true],by simp [sequence]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u++v,by simp [sequence]⟩

theorem uniform_words (F : C(Site,Spin)) :
    (∀ ε : ℝ, 0 < ε → ∃ w : List Bool, ∀ t : Site, ‖run t.val w - F t‖ < ε) ↔
      (∀ t, (F t)ᴴ * F t = 1) ∧ F left ∈ finitePart ∧
      (∀ t, (F t).det = (F left).det) ∧ F right = diagEnd (F left).det := by
  rw [← classification]
  change _ ↔ F ∈ closure (programs : Set Board)
  rw [Metric.mem_closure_iff]
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro hε
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨sequence w,sequence_mem _,?_⟩
    rw [dist_comm,ContinuousMap.dist_lt_iff (f := sequence w) (g := F) hε]
    intro t
    rw [dist_eq_norm,execute]; exact hw t
  rintro ⟨Y,hY,h⟩
  obtain ⟨w,rfl⟩ := actual hY
  rw [dist_comm,ContinuousMap.dist_lt_iff (f := sequence w) (g := F) hε] at h
  exact ⟨w,fun t => by rw [← execute,← dist_eq_norm]; exact h t⟩

end QGCT.Continuum
