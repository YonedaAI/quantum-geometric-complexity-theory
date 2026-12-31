module

public import QGCT.Ensemble.Projection

/-!
# Finite interpolation with duplicate and inactive controls
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}

theorem individual (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0)
    (he : t j ≠ t i) : Isolates (groupOne t) i {j} := by
  obtain ⟨g,hg,hr⟩ := witness_pulse ht
  by_cases hz : t j = 0
  · exact separate_zero (quotient ht hi) hg (by rwa [hr]) (by rw [hr]; exact ht _)
      ((hr j).trans hz)
  apply separate (quotient ht hi) (quotient ht hz) hg
  rw [hr,hr]
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact he e.symm
  exact he (by linarith [hp i,hp j])

theorem interpolate (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i)
    (hu : ∀ i, Special (f i)) (he : ∀ i j, t i = t j → f i = f j)
    (hz : ∀ i, t i = 0 → f i = 1) (K : Finset I) :
    ∃ g ∈ (groupOne t).runs, ∀ i ∈ K, g i = f i := by
  let J := K.filter (fun i => t i = 0)
  suffices h : ∀ L : Finset I, (∀ i ∈ L, t i ≠ 0) →
      ∃ g ∈ (groupOne t).runs, ∀ i ∈ L ∪ J, g i = f i by
    obtain ⟨g,hg,hl⟩ := h (K.filter (fun i => t i ≠ 0)) (by simp)
    refine ⟨g,hg,fun i hi => hl i ?_⟩
    by_cases h : t i = 0 <;> simp [J,hi,h]
  intro L hL
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨1,(groupOne t).runs.one_mem,?_⟩
    intro i hi
    have h : t i = 0 := (Finset.mem_filter.mp (by simpa using hi : i ∈ J)).2
    exact (hz i h).symm
  | @insert i L _ ih =>
    obtain ⟨g,hg,hl⟩ := ih (fun j hj => hL j (mem_insert_of_mem hj))
    have hi := hL i (mem_insert_self _ _)
    let U := L ∪ J
    have hh : ∃ u ∈ (groupOne t).runs, u i = f i ∧ ∀ j ∈ U, u j = f j := by
      by_cases h : ∃ j ∈ U, t j = t i
      · obtain ⟨j,hj,heq⟩ := h
        exact ⟨g,hg,(together hg.1 heq.symm).trans ((hl j hj).trans (he j i heq)),hl⟩
      have hc := finitely (quotient ht hi) (Finset.finite_toSet U)
        (fun j hj => individual ht hp hi (fun heq => h ⟨j,hj,heq⟩))
      obtain ⟨u,hu',hc,huK⟩ := hc _ (((groupOne t).valid hg i).adjoint.mul (hu i))
      refine ⟨g*u,(groupOne t).runs.mul_mem hg hu',?_,?_⟩
      · rw [Pi.mul_apply,hc,← Matrix.mul_assoc,other ((groupOne t).valid hg i).1,one_mul]
      intro j hj
      rw [Pi.mul_apply,huK j hj,mul_one,hl j hj]
    obtain ⟨u,hu',hui,hU⟩ := hh
    refine ⟨u,hu',?_⟩
    intro j hj
    rw [insert_union,mem_insert] at hj
    rcases hj with rfl|hj
    · exact hui
    exact hU j hj

end QGCT.Ensemble
