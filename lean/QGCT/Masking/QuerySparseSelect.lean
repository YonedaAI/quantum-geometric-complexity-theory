module

public import QGCT.Masking.QuerySparseCharge

/-!
# Sparse weighted selection with a signed objective

Select s columns from a frame of squared Hilbert–Schmidt norm at most R.
The accumulated amplitude cost is at most s/R. The signed objective keeps
a fraction s/(8R), and the frame bound increases by at most a factor two.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type*} [Fintype I] {x : I → H} {p a C : I → ℝ} {R : ℝ} {s : ℕ}
    {A V : Module.End ℂ H}

theorem weight (hr : 0 < R) (ha : 0 < ∑ i, a i)
    (hc : ∀ i, 0 ≤ C i) (hl : ∑ i, C i ≤ 4*R) :
    ∃ i, ∃ w : ℝ, 0 < w ∧ w * C i < 1 ∧ (∑ j, a j)/(8*R) ≤ w * a i := by
  have hh : ∃ i, (∑ j, a j) * C i < 8*R*a i := by
    by_contra! h
    have ht := sum_le_sum (s := univ) (fun i _ => h i)
    rw [← mul_sum,← mul_sum] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hl ha.le,mul_pos hr ha]
  obtain ⟨i,hi⟩ := hh
  have hu := lt_of_le_of_lt (mul_nonneg ha.le (hc i)) hi
  have hp : 0 < a i := pos_of_mul_pos_right hu (by positivity)
  refine ⟨i,(∑ j, a j)/(8*R*a i),by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact hi
  exact le_of_eq (by field_simp)

variable [FiniteDimensional ℂ H]

theorem step (hr : 0 < R) (ha : 0 < ∑ i, a i) (hx : Frame x)
    (hp : ∑ i, p i^2 ≤ 1) (h : Pair A V) (hv : potential x V ≤ 2*R) :
    ∃ i, ∃ w : ℝ, 0 < w ∧ w * p i^2 ≤ 1/R ∧ (∑ j, a j)/(8*R) ≤ w * a i ∧
      ∃ Y, Pair (bump (move A (1/R)) (x i) (-w)) Y ∧
        potential x Y ≤ potential x V + 1 := by
  obtain ⟨Y,hY⟩ := h.move (one_div_pos.mpr hr)
  have hs := (release x h hY hr).2.1
  have hc (i) : 0 ≤ charge Y R (slack x V Y) (x i) (p i) :=
    add_nonneg (add_nonneg (hY.pos_inv _) (by positivity)) (by positivity)
  obtain ⟨i,w,hw,he,hh⟩ := weight hr ha hc (total_charge h hY hr hp hv)
  obtain ⟨ht,hu,hb⟩ := charge_safe hY hr hs hw _ _ he
  refine ⟨i,w,hw,ht,hh,_,hY.update hw.le hu,?_⟩
  apply (potential_update hx hw _ hu).trans
  unfold slack at hb
  linarith only [hb]

theorem iterate (hr : 0 < R) (ha : 0 < ∑ i, a i) (hx : Frame x)
    (hp : ∑ i, p i^2 ≤ 1) (hb : ∑ i, ‖x i‖^2 ≤ R) (hs : (s:ℝ) ≤ R) :
    ∃ (j : Fin s → I) (w : Fin s → ℝ), (∀ i, 0 < w i) ∧
      (∑ i, w i * p (j i)^2) ≤ s/R ∧
      s * ((∑ l, a l)/(8*R)) ≤ (∑ i, w i * a (j i)) ∧
      ∃ A V, Pair A V ∧ potential x V ≤ R+s ∧
        ∀ y, prob A y = (1+s/R)*‖y‖^2 - ∑ i, w i * ‖inner ℂ (x (j i)) y‖^2 := by
  induction s with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,by simp,1,1,initial,?_,fun y => ?_⟩
    · have hh (y : H) : prob 1 y = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
      simpa [potential,hh] using hb
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_div,add_zero,
      one_mul,sub_zero]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) y
  | succ s ih =>
    rw [Nat.cast_succ] at hs
    obtain ⟨j,w,hw,hw',ha',A,V,h,hv,he⟩ := ih (by linarith)
    obtain ⟨i,u,hu,hu',ha'',Y,hY,hp'⟩ := step hr ha hx hp h (by linarith)
    refine ⟨Fin.cons i j,Fin.cons u w,?_,?_,?_,_,Y,hY,?_,fun y => ?_⟩
    · intro l
      cases l using Fin.cases <;> simp [hu,hw]
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_succ,add_div]
      linarith only [hu',hw']
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_succ,add_mul,one_mul]
      linarith only [ha',ha'']
    · rw [Nat.cast_succ]
      linarith only [hv,hp']
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_succ,bump_eval,move_eval,he]
    ring

theorem select (hr : 0 < R) (ha : 0 < ∑ i, a i) (hx : Frame x)
    (hp : ∑ i, p i^2 ≤ 1) (hb : ∑ i, ‖x i‖^2 ≤ R) (hs : (s:ℝ) ≤ R) :
    ∃ (j : Fin s → I) (w : Fin s → ℝ), (∀ i, 0 < w i) ∧
      (∑ i, w i * p (j i)^2) ≤ s/R ∧
      s * ((∑ l, a l)/(8*R)) ≤ (∑ i, w i * a (j i)) ∧
      ∀ y, (∑ i, w i * ‖inner ℂ y (x (j i))‖^2) ≤ 2*‖y‖^2 := by
  obtain ⟨j,w,hw,hp',ha',A,V,h,_,he⟩ := iterate hr ha hx hp hb hs
  refine ⟨j,w,hw,hp',ha',fun y => ?_⟩
  have hh := h.pos y
  rw [he] at hh
  have hu := mul_le_mul_of_nonneg_right ((div_le_one hr).mpr hs) (sq_nonneg ‖y‖)
  have ht (z : H) : ‖inner ℂ y z‖ = ‖inner ℂ z y‖ := by
    rw [← inner_conj_symm y z,Complex.norm_conj]
  simp only [ht]
  linarith only [hh,hu]

end Coherent.Sparsify

end QGCT.Masking
