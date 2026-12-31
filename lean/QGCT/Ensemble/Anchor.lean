module

public import QGCT.Ensemble.Truncate

/-!
# The finite set of possible limits at zero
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

theorem finite_zero : Finite (reach tick (reflect 0)) :=
  Nat.finite_of_card_ne_zero (by rw [zero_count]; decide)

structure Anchored (t : I → ℝ) (f : I → Spin) (A : Spin) : Prop where
  finite : f ∈ words t
  endpoint : A ∈ reach tick (reflect 0)
  determinant : ∀ i, (f i).det = A.det
  steady : AtZero t f A

theorem Anchored.mul (ht : ∀ i, |t i| < 1) (hf : Anchored t f A) (hg : Anchored t g B) :
    Anchored t (f*g) (A*B) := by
  refine ⟨(words t).mul_mem hf.finite hg.finite,Submonoid.mul_mem _ hf.endpoint hg.endpoint,
    fun i => by rw [Pi.mul_apply,det_mul,hf.determinant,hg.determinant,det_mul],?_⟩
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := hf.steady _ (half_pos hε)
  obtain ⟨s,hs,hs'⟩ := hg.steady _ (half_pos hε)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro i hi
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hi
  have hb := (phase_bound (by norm_num : |(0:ℝ)| < 1) hg.endpoint).1
  refine (multiplication (unitary_bank ht (word_mem hf.finite) i) hb (g i) A).trans_lt ?_
  linarith [hr' i hx,hs' i hy]

theorem anchored_clock (t : I → ℝ) : Anchored t (clock I) tick :=
  ⟨Submonoid.subset_closure (by simp),(available _ _).1,fun _ => rfl,
    fun ε hε => ⟨1,one_pos,fun i _ => by simpa [clock]⟩⟩

theorem anchored_mirror (ht : ∀ i, |t i| < 1) : Anchored t (mirrors t) (reflect 0) := by
  refine ⟨Submonoid.subset_closure (by simp),(available _ _).2,
    fun i => (det_reflect (ht i)).trans (det_reflect (by norm_num : |(0:ℝ)| < 1)).symm,?_⟩
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (reflect_continuous.continuousAt (x := 0)) ε hε
  exact ⟨r,hr,fun i hi => by
    rw [← dist_eq_norm]
    exact h (by simpa [Real.dist_eq])⟩

theorem anchored_one (t : I → ℝ) : Anchored t 1 1 :=
  ⟨(words t).one_mem,Submonoid.one_mem _,fun _ => rfl,
    fun ε hε => ⟨1,one_pos,fun i _ => by simpa⟩⟩

theorem word_anchor (ht : ∀ i, |t i| < 1) (hf : f ∈ words t) :
    ∃ A, Anchored t f A := by
  unfold words at hf
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · exact ⟨_,anchored_clock t⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨_,anchored_mirror ht⟩
  | one => exact ⟨_,anchored_one t⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A,ha⟩ := hx
    obtain ⟨B,hb⟩ := hy
    exact ⟨_,ha.mul ht hb⟩

theorem anchor_word (ht : ∀ i, |t i| < 1) (ha : A ∈ reach tick (reflect 0)) :
    ∃ f, Anchored t f A := by
  let S : Submonoid Spin := {
    carrier := {B | ∃ g, Anchored t g B}
    one_mem' := ⟨_,anchored_one t⟩
    mul_mem' := by
      rintro X Y ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x*y,hx.mul ht hy⟩ }
  have hs : (S : Set Spin) ⊆ (reach tick (reflect 0) : Set Spin) := by
    rintro B ⟨f,hf⟩
    exact hf.endpoint
  have hc := ((Set.finite_coe_iff.mp finite_zero).subset hs).isClosed
  suffices h : reach tick (reflect 0) ≤ S from h ha
  apply Submonoid.topologicalClosure_minimal _ _ hc
  apply Submonoid.closure_le.mpr
  rintro X (rfl|hx)
  · exact ⟨_,anchored_clock t⟩
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ⟨_,anchored_mirror ht⟩

end QGCT.Ensemble
