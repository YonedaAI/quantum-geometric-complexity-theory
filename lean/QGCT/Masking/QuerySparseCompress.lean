module

public import QGCT.Masking.QuerySparseFrame

/-!
# A square-root loss for compressing a bilinear statistic

Select one side, project the other onto the selected span and then
select its columns. At the second step the dimension budget is already
the target support. Only one square-root loss remains.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify.ListFrame

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I J : Type} [Fintype I] [Fintype J] {n t s : ℕ} {ρ R : ℝ}

theorem renorm (D : ListFrame n t I H) (j : Fin s → I) (w : Fin s → ℝ)
    (hw : ∀ i, 0 < w i) (hr : 0 < ρ) (hp : ∑ i, w i * D.p (j i)^2 ≤ ρ^2)
    (hx : ∀ z, ∑ i, w i * ‖inner ℂ z (D.x (j i))‖^2 ≤ 2*‖z‖^2) :
    ∃ E : ListFrame n t (Fin s) H, ∀ i f,
      ((2*ρ:ℝ):ℂ) • E.entry i f = (w i:ℂ) • D.entry (j i) f := by
  let x := fun i => ((Real.sqrt (w i)/2:ℝ):ℂ) • D.x (j i)
  let p := fun i => Real.sqrt (w i) * D.p (j i)/ρ
  have ht : ∑ i, p i ^ 2 ≤ 1 := by
    simp only [p,div_pow,mul_pow,Real.sq_sqrt (hw _).le,← sum_div]
    exact (div_le_one (by positivity)).mpr hp
  have hf : Frame x := by
    intro z
    simp only [x,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      div_pow,Real.sq_sqrt (hw _).le,div_mul_eq_mul_div,← sum_div]
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hx z,sq_nonneg ‖z‖]
  refine ⟨⟨D.S ∘ j,fun i => D.length (j i),p,ht,x,hf⟩,fun i f => ?_⟩
  simp only [entry,p,x,Function.comp_apply,smul_smul]
  congr 1
  push_cast
  have hh : (Real.sqrt (w i):ℂ)^2 = w i := by exact_mod_cast Real.sq_sqrt (hw i).le
  field_simp
  ring_nf
  rw [hh]
  ring

theorem contribution (D : ListFrame n t I H) (E : ListFrame n t (Fin s) H)
    (j : Fin s → I) (w : Fin s → ℝ)
    (h : ∀ i f, ((2*ρ:ℝ):ℂ) • E.entry i f = (w i:ℂ) • D.entry (j i) f)
    (L : Functional n) (Y : BooleanFunction n → H) :
    2*ρ * E.product L Y =
      ∑ i, w i * L (fun f => (inner ℂ (D.entry (j i) f) (Y f)).re) := by
  rw [expand,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← smul_eq_mul (2*ρ),← smul_eq_mul (w i),← map_smul,← map_smul]
  apply congrArg L
  funext f
  have hh := congrArg (fun z => (inner ℂ z (Y f)).re) (h i f)
  simpa only [Pi.smul_apply,smul_eq_mul,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hh

variable [FiniteDimensional ℂ H]

theorem reduce (D : ListFrame n t I H) (L : Functional n) (Y : BooleanFunction n → H)
    (h : 0 < D.product L Y) (he : D.energy ≤ R) (hs : 0 < s) (hr : (s:ℝ) ≤ R) :
    ∃ E : ListFrame n t (Fin s) H,
      Real.sqrt (s/R) * D.product L Y ≤ 16 * E.product L Y := by
  let a (i : I) := L (fun f => (inner ℂ (D.entry i f) (Y f)).re)
  have ha : D.product L Y = ∑ i, a i := expand L D Y
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  obtain ⟨j,w,hw,hp,hu,hx⟩ := Sparsify.select hR (h.trans_eq ha) D.frame D.unit he hr
  let ρ := Real.sqrt (s/R)
  have hρ : 0 < ρ := by unfold ρ;positivity
  have ht : ρ^2 = s/R := Real.sq_sqrt (by positivity)
  obtain ⟨E,hh⟩ := renorm D j w hw hρ (hp.trans_eq ht.symm) hx
  have hb : 2*ρ*E.product L Y = ∑ i, w i * a (j i) := contribution D E j w hh L Y
  refine ⟨E,le_of_mul_le_mul_left ?_ hρ⟩
  change ρ*(ρ*D.product L Y) ≤ _
  rw [← mul_assoc,← sq,ht,ha]
  rw [← hb] at hu
  field_simp at hu ⊢
  linarith only [hu]

theorem compress (D : ListFrame n t I H) (E : ListFrame n t J H) (L : Functional n)
    (h : 0 < D.cross L E) (he : D.energy ≤ R) (hs : 0 < s) (hr : (s:ℝ) ≤ R) :
    ∃ U V : ListFrame n t (Fin s) H, Real.sqrt (s/R) * D.cross L E ≤ 256 * U.cross L V := by
  obtain ⟨U,hu⟩ := reduce D L E.value h he hs hr
  obtain ⟨F,hf,hh⟩ := project_range L U E
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  change Real.sqrt (s/R) * D.cross L E ≤ 16*U.cross L E at hu
  have hp : 0 < F.cross L U := by
    rw [hh]
    linarith only [hu,mul_pos (by positivity : 0 < Real.sqrt (s/R)) h]
  rw [Fintype.card_fin] at hf
  obtain ⟨V,hv⟩ := reduce F L U.value hp hf hs le_rfl
  rw [div_self (by positivity),Real.sqrt_one,one_mul,← cross,← cross,hh] at hv
  exact ⟨V,U,by linarith only [hu,hv]⟩

end Coherent.Sparsify.ListFrame

end QGCT.Masking
