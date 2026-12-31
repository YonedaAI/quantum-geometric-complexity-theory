module

public import QGCT.Masking.QueryCancellation
public import QGCT.Masking.QueryProjection

/-!
# Converting orthogonal translation families into one exact effect

Project onto the span of the states from all translations of the
first table. Orthogonality with every generator suffices to reject
every translation of the other table with certainty.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n t : ℕ} {Z : Type} [Fintype Z] {f g : BooleanFunction n}
    {v : BooleanFunction n → Space n Z} {p q ε : ℝ}

theorem Reaches.norm (h : Reaches (bitOracle Z) t v) (f : BooleanFunction n) :
    ‖v f‖ = 1 := by
  obtain ⟨x,hx,U,hu⟩ := h
  rw [← hu f,queryRun_norm,hx]

theorem Reaches.test (h : Reaches (bitOracle Z) t v) {P : Module.End ℂ (Space n Z)}
    (hs : P.IsSymmetric) (hp : IsEffect P) :
    ∃ E : Experiment n t, ∀ f, E.accept f = prob P (v f) := by
  obtain ⟨x,hx,U,hu⟩ := h
  refine ⟨{ Z := Z, x := x, unit := hx, U := U, A := P, symm := hs, effect := hp },fun f => ?_⟩
  exact congrArg (prob P) (hu f)

theorem Close.constant_gap (h : Close f g t ε) (E : Experiment n t)
    (hf : ∀ a, E.accept (translates f a) = p)
    (hg : ∀ a, E.accept (translates g a) = q) : |p-q| ≤ ε := by
  have hh := h E.Z E.x E.unit E.U E.A E.symm E.effect
  change |(∑ a, E.accept (translates f a)) - (∑ a, E.accept (translates g a))| ≤ _ at hh
  simp only [hf,hg,sum_const,card_univ,Moments.rows,nsmul_eq_mul] at hh
  push_cast at hh
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n),mul_comm] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

def Disjoint (f g : BooleanFunction n) (t : ℕ) : Prop :=
  ∃ E : Experiment n t, (∀ a, E.accept (translates f a) = 1) ∧
    (∀ a, E.accept (translates g a) = 0)

theorem Disjoint.excludes (h : Disjoint f g t) (he : ε < 1) : ¬ Close f g t ε := by
  obtain ⟨E,hf,hg⟩ := h
  intro hc
  exact he.not_ge (by simpa using hc.constant_gap E hf hg)

theorem Reaches.disjoint (h : Reaches (bitOracle Z) t v)
    (ho : ∀ a b, inner ℂ (v (translates f a)) (v (translates g b)) = 0) :
    Disjoint f g t := by
  let K := Submodule.span ℂ (Set.range (fun a => v (translates f a)))
  let P : Module.End ℂ (Space n Z) := K.starProjection.toLinearMap
  have hp : P.IsSymmetricProjection := K.isSymmetricProjection_starProjection
  have hm : IsEffect P := by
    intro x
    rw [Moments.projection_prob hp]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le x) 2⟩
  obtain ⟨E,hE⟩ := h.test hp.isSymmetric hm
  refine ⟨E,fun a => ?_,fun b => ?_⟩
  · have hx : v (translates f a) ∈ K := Submodule.subset_span ⟨a,rfl⟩
    have he : P (v (translates f a)) = v (translates f a) := K.starProjection_eq_self_iff.mpr hx
    rw [hE,Moments.projection_prob hp,he,h.norm,one_pow]
  have hu (x : Space n Z) (hx : x ∈ K) : inner ℂ x (v (translates g b)) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a,rfl⟩ := h
      exact ho a b
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | smul _ _ _ ha => rw [inner_smul_left,ha,mul_zero]
  have hv : inner ℂ (P (v (translates g b))) (v (translates g b)) = 0 :=
    hu _ (K.starProjection_apply_mem _)
  rw [hE,prob,inner_eq_zero_symm.mpr hv,Complex.zero_re]

end Coherent

end QGCT.Masking
