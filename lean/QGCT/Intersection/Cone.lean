module

public import QGCT.Intersection.GramBound

/-!
# A simultaneous comparison on a finite family of projection ranges
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Background

variable (f : I → End 𝕜 H) (T E : End 𝕜 H)

omit [DecidableEq I] in
theorem collapsed (ht : T.IsSymmetricProjection) {u : I → H} {v : H}
    (hu : ∀ i, ‖u i - T (u i)‖ ≤ δ*‖u i‖) (he : ∀ i, T (u i) = v) :
    Fintype.card I * (1-δ^2) * (∑ i, ‖u i‖^2) ≤ ‖∑ i, u i‖^2 := by
  have h₁ : (1-δ^2)*(∑ i, ‖u i‖^2) ≤ Fintype.card I*‖v‖^2 := by
    have hh := sum_le_sum (s:=univ) fun i _ => Angles.projected_sq ht (hu i)
    simpa only [← mul_sum,he,sum_const,card_univ,nsmul_eq_mul] using hh
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (Angles.contract ht (∑ i, u i)) 2
  rw [map_sum] at h₂
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul 𝕜,norm_smul,
    RCLike.norm_natCast,mul_pow] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

def cone :
    (((i : I) → LinearMap.range (f i)) × LinearMap.range T) →ₗ[𝕜]
    ((I → LinearMap.range T) × LinearMap.range E) where
  toFun z := (fun i => T.rangeRestrict (z.1 i) - z.2, E.rangeRestrict (∑ i, (z.1 i : H)))
  map_add' u v := by
    apply Prod.ext
    · funext i; simp; abel
    · simp [sum_add_distrib]
  map_smul' a u := by
    apply Prod.ext
    · funext i; simp [smul_sub]
    · simp [← Finset.smul_sum]

theorem cone_inj [Nonempty I] (hf : ∀ i, (f i).IsSymmetricProjection)
    (ht : T.IsSymmetricProjection) (hd : E.IsSymmetricProjection) (hδ : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x : H, ‖E x - f i (f j x)‖ ≤ δ*‖x‖)
    (htop : ∀ i, ∀ x ∈ LinearMap.range (f i), ‖x - T x‖ ≤ δ*‖x‖)
    (hgap : 1+((Fintype.card I:ℝ)-1)*δ < Fintype.card I * (1-δ^2)) :
    Function.Injective (cone f T E) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ hzero
  let x (i : I) : H := u i
  have hx : ∀ i, f i (x i) = x i := fun i => Angles.fixed (hf i) (u i).property
  have he : ∀ i, T (x i) = v := by
    intro i
    have hh : T.rangeRestrict (x i) - v = 0 := congrFun (congrArg Prod.fst hzero) i
    exact congrArg Subtype.val (sub_eq_zero.mp hh)
  have hs : E (∑ i, x i) = 0 := congrArg Subtype.val (congrArg Prod.snd hzero)
  have hl := collapsed T ht (u:=x) (fun i => htop i _ (u i).property) he
  have hu := gram f hf hd hδ h (w:=x) (by simp only [hx,hs])
  simp only [hx] at hu
  have hz : ∑ i, ‖x i‖^2 = 0 := by
    have hn : 0 ≤ ∑ i, ‖x i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    by_contra h'
    exact (mul_lt_mul_of_pos_right hgap (lt_of_le_of_ne hn (Ne.symm h'))).not_ge (hl.trans hu)
  have h0 (i : I) : x i = 0 := by
    simpa using (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖x j‖)).mp hz i (mem_univ i)
  refine Prod.ext (funext fun i => Subtype.ext (h0 i)) (Subtype.ext ?_)
  obtain ⟨i⟩ := ‹Nonempty I›
  change (v : H) = 0
  simpa only [h0,map_zero] using (he i).symm

theorem cone_rank [FiniteDimensional 𝕜 H] [Nonempty I]
    (hf : ∀ i, (f i).IsSymmetricProjection)
    (ht : T.IsSymmetricProjection) (hd : E.IsSymmetricProjection) (hδ : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x : H, ‖E x - f i (f j x)‖ ≤ δ*‖x‖)
    (htop : ∀ i, ∀ x ∈ LinearMap.range (f i), ‖x - T x‖ ≤ δ*‖x‖)
    (hgap : 1+((Fintype.card I:ℝ)-1)*δ < Fintype.card I * (1-δ^2)) :
    (∑ i, finrank 𝕜 (LinearMap.range (f i))) + finrank 𝕜 (LinearMap.range T) ≤
      Fintype.card I * finrank 𝕜 (LinearMap.range T) + finrank 𝕜 (LinearMap.range E) := by
  have hi := cone_inj f T E hf ht hd hδ h htop hgap
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [finrank_prod,finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] using hr

end Background
end QGCT.Intersection
