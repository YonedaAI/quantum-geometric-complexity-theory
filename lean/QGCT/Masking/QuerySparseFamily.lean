module

public import QGCT.Masking.QuerySparseSource

/-!
# Compressing a one-sided test between families of Boolean tables

The number of selected rows, counted with multiplicity, controls the
rank. The two families may use any common finite index type.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify.ListFrame

open Fingerprint
open Coherent.Dense.Quadratic (Sparse)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I J : Type} [Fintype I] [Fintype J] {n t q s : ℕ} {R : ℝ}

variable {K : Type} [Fintype K]

def contrast (a b : J → BooleanFunction n) : Functional n where
  toFun φ := (∑ j, φ (a j)) - ∑ j, φ (b j)
  map_add' := by intros; simp only [Pi.add_apply,sum_add_distrib];ring
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum,mul_sub]

theorem self_contrast (D : ListFrame n t I H) (a b : J → BooleanFunction n) :
    D.cross (contrast a b) D =
      (∑ j, ‖D.value (a j)‖^2) - ∑ j, ‖D.value (b j)‖^2 := by
  have he (f) : (inner ℂ (D.value f) (D.value f)).re =
      ‖D.value f‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [cross,product,contrast,LinearMap.coe_mk,AddHom.coe_mk,he]

theorem project_selected [FiniteDimensional ℂ H] (D : ListFrame n t I H)
    (a b : J → BooleanFunction n) (u : K → J) (hu : Function.Injective u) :
    ∃ E : ListFrame n t I H, E.S = D.S ∧ E.energy ≤ Fintype.card K ∧
      (∑ i, ‖D.value (a (u i))‖^2) - (∑ j, ‖D.value (b j)‖^2) ≤ E.cross (contrast a b) E := by
  let W := Submodule.span ℂ (Set.range (fun i => D.value (a (u i))))
  refine ⟨D.project W,rfl,(D.project_energy W).trans
    (Nat.cast_le.mpr (finrank_range_le_card (R := ℂ) (fun i => D.value (a (u i))))),?_⟩
  rw [self_contrast]
  apply sub_le_sub
  · have hh : ∑ j ∈ univ.image u, ‖(D.project W).value (a j)‖ ^ 2 ≤
        ∑ j, ‖(D.project W).value (a j)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    rw [sum_image hu.injOn] at hh
    refine le_trans (le_of_eq ?_) hh
    apply sum_congr rfl
    intro i _
    have hi : D.value (a (u i)) ∈ W := Submodule.subset_span ⟨i,rfl⟩
    rw [project_value,W.starProjection_eq_self_iff.mpr hi]
  apply sum_le_sum
  intro j _
  rw [project_value]
  exact pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le _) 2

theorem select_frame [Nonempty I] (a b : J → BooleanFunction n) (u : K → J)
    (hu : Function.Injective u) (S : I → Finset (BitString n)) (ht : ∀ i, #(S i) ≤ t)
    {A : Module.End ℂ (Space n (Bool × I))} (ha : A.IsSymmetric) (hb : IsEffect A)
    (hp : (Fintype.card K:ℝ)/2 ≤ ∑ i, prob A (state S (a (u i))))
    (hn : ∑ j, prob A (state S (b j)) ≤ (Fintype.card K:ℝ)/8)
    : ∃ E : ListFrame n t I (Space n (Bool × I)), E.S = S ∧ E.energy ≤ Fintype.card K ∧
      (Fintype.card K:ℝ)/8 ≤ E.cross (contrast a b) E := by
  obtain ⟨E,hS,he,hh⟩ := (source S ht ha hb).project_selected a b u hu
  simp only [source_value] at hh
  have hi := sum_le_sum (s := univ) fun i _ =>
    loss A ((reaches S ht).norm (a (u i)))
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hi
  have hj := sum_le_sum (s := univ) fun j _ => effect_bound ha hb (state S (b j))
  have hc : (Fintype.card K:ℝ)/8 ≤ E.cross (contrast a b) E := by
    linarith only [hi,hj,hp,hn,hh]
  exact ⟨E,hS,he,hc⟩

theorem distinguish [Nonempty I] (a b : J → BooleanFunction n) (u : K → J)
    (hu : Function.Injective u) (S : I → Finset (BitString n)) (ht : ∀ i, #(S i) ≤ t)
    {A : Module.End ℂ (Space n (Bool × I))} (ha : A.IsSymmetric) (hb : IsEffect A)
    (hp : (Fintype.card K:ℝ)/2 ≤ ∑ i, prob A (state S (a (u i))))
    (hn : ∑ j, prob A (state S (b j)) ≤ (Fintype.card K:ℝ)/8)
    (hs : 0 < s) (hr : s ≤ Fintype.card K) (hq : s ≤ 2^q) :
    ∃ F : Experiment n t, Sparse F (q+4) (fun _ => 0) ∧
      Real.sqrt (s/(Fintype.card K:ℝ)) * Fintype.card K ≤
        16384 * |(∑ j, F.accept (a j)) - ∑ j, F.accept (b j)| := by
  have hk : (0:ℝ) < Fintype.card K := by exact_mod_cast hs.trans_le hr
  obtain ⟨E,_,he,hc⟩ := select_frame a b u hu S ht ha hb hp hn
  obtain ⟨F,hF,hd⟩ := E.compress_test E (contrast a b)
    (lt_of_lt_of_le (by positivity) hc) he hs (Nat.cast_le.mpr hr) hq
  refine ⟨F,hF,?_⟩
  change _ ≤ 16384 * |contrast a b F.accept|
  linarith only [hd,mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (s/(Fintype.card K:ℝ)))]

end Coherent.Sparsify.ListFrame

end QGCT.Masking
