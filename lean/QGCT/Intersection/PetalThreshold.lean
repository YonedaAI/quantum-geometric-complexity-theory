module

public import QGCT.Intersection.PetalTests

/-!
# Sharp error threshold for the isolated sunflower test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Petals

/-- Only the singleton, whole and empty projections are tested.
The third projection may have positive rank. -/
def Star (I : Type) (d : ℝ) : Prop :=
  ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U),
    FiniteDimensional ℝ U ∧
    ∃ (T E : End ℝ U) (p : I → End ℝ U),
      T.IsSymmetricProjection ∧ E.IsSymmetricProjection ∧
      (∀ i, (p i).IsSymmetricProjection) ∧
      finrank ℝ (LinearMap.range E) < finrank ℝ (LinearMap.range T) ∧
      (∀ i, finrank ℝ (LinearMap.range (p i)) = finrank ℝ (LinearMap.range T)) ∧
      (∀ i j, i ≠ j → ∀ x : U, ‖E x - p i (p j x)‖ ≤ d*‖x‖) ∧
      (∀ i (x : U), ‖p i x - T (p i x)‖ ≤ d*‖x‖) ∧
      (∀ i (x : U), ‖p i x - p i (T x)‖ ≤ d*‖x‖) ∧
      (∀ i (x : U), ‖E x - p i (E x)‖ ≤ d*‖x‖) ∧
      (∀ x : U, ‖E x - T (E x)‖ ≤ d*‖x‖)

theorem star_iff (I : Type) [Fintype I] [Nonempty I] {d : ℝ}
    (hd : 0 ≤ d) (hu : d ≤ 1) :
    Star I d ↔ Fintype.card I * (1-d^2) ≤ 1+((Fintype.card I:ℝ)-1)*d := by
  constructor
  · rintro ⟨U,hn,hi,hdim,T,E,p,ht,he,hp,hc,hf,h,hh,_⟩
    by_contra! hg
    have hg' := Background.cone_rank p T E hp ht he hd h
      (fun i x hx => by simpa only [Angles.fixed (hp i) hx] using hh i x) hg
    simp only [hf,sum_const,card_univ,smul_eq_mul] at hg'
    omega
  intro hg
  let V := exampleArray I hd hu
  refine ⟨Indicator.Ambient I,inferInstance,inferInstance,inferInstance,ray (axis V),0,
    (fun i => ray (V.vec i)), ray_proj (axis_unit V hd),?_,fun i => ray_proj (V.unit i),
    ?_,?_,?_,after V hd hg,before V hd hg,?_,?_⟩
  · exact ⟨by show (0:End ℝ (Indicator.Ambient I)) * 0 = 0; simp,by intro x y; simp⟩
  · rw [ray_rank (axis_unit V hd)]; simp
  · intro i
    rw [ray_rank (V.unit i),ray_rank (axis_unit V hd)]
  · intro i j h x
    rw [LinearMap.zero_apply,zero_sub,norm_neg]
    exact pair_error V hd h x
  · intro i x; simp; positivity
  · intro x; simp; positivity

end Petals
end QGCT.Intersection
