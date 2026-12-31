module

public import QGCT.Masking.QueryTaggedRange

/-!
# Polynomial overheads and simultaneous existence on every large cube

All powers at least c and any polynomially bounded moment order are
covered by one cheap reference. The two precision parameters for
selecting the monitoring set and selecting the edits may grow as any
fixed polynomials.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Tagged

variable {n m c d k : ℕ} {M D T : ℕ → ℕ}

theorem order_poly (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) :
    PolynomiallyBounded (fun n => order n (D n) (T n)) := by
  unfold order width
  fun_prop

theorem bound_poly (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) :
    PolynomiallyBounded (fun n => bound n (D n) (T n)) := by
  unfold bound delta sliceCost Oscillation.mass width
  fun_prop

theorem constant_poly (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) (c : ℕ) :
    PolynomiallyBounded (fun n => constant n (D n) (T n) c) := by
  have hh := bound_poly hd ht
  unfold constant delta sliceCost
  have hw : PolynomiallyBounded (fun n => width (D n)) := by unfold width;fun_prop
  fun_prop

theorem loss_poly (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) (c : ℕ) :
    PolynomiallyBounded (fun n => lossFactor n (D n) (T n) c) := by
  have hh := constant_poly hd ht c
  unfold lossFactor
  fun_prop

theorem Interior.families (h : Interior M) (hc : 0 < c)
    (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T)
    (hc' : ∀ᶠ n in atTop, 2*c ≤ D n) :
    ∀ᶠ n in atTop, ∃ u v : BooleanFunction n,
      Family univ u v (M n) c (D n) (T n) (depth n (M n)) := by
  have hk := order_poly hd (show PolynomiallyBounded (fun n => T n+1) by fun_prop)
  have hh := bound_poly hd hk
  have hb : PolynomiallyBounded (fun n => 2*bound n (D n) (order n (D n) (T n+1))) := by fun_prop
  have hw : PolynomiallyBounded (fun n => width (D n)) := by unfold width;fun_prop
  have hu := (Oscillation.poly hw).2
  have hp : PolynomiallyBounded (fun n => 4*c*(8*c)^2*Oscillation.mass n (width (D n)) ^ c) :=
    by fun_prop
  filter_upwards [h.many (fun n => 2*(T n+1+1002*(n+3))) (by fun_prop),
    h.thin _ hp,h.thin (fun _ => 2) (by fun_prop),offsets hd,
    growth_geometric hb Dense.root_gt,hc',eventually_gt_atTop 0] with n hn hr hl ha he hD hn'
  have hm : 0 < M n := by omega
  obtain ⟨hδ,hδ'⟩ := depth_spec hm hl
  have hf : 2*((bound n (D n) (order n (D n) (T n+1)):ℝ)*root n) ≤ 2^n := by
    rw [← root_sq,sq,← mul_assoc]
    push_cast at he
    exact mul_le_mul_of_nonneg_right he (root_pos n).le
  obtain ⟨A,hA,hs⟩ := ha
  rw [mul_right_comm] at hr
  have hcst := hn.trans (Nat.le_mul_of_pos_left (M n) hδ)
  have hcub : 2^depth n (M n) * M n ≤ #(univ : Finset (BitString n)) := by
    rw [card_univ,rows]
    exact hδ'
  obtain ⟨v,hv⟩ := family hn' hc hD hm hcub hA hs hr hf hcst
  exact ⟨_,v,hv⟩

theorem Interior.level (h : Interior M) (P : ℕ → ℕ) (hp : PolynomiallyBounded P) :
    ∀ᶠ n in atTop, P n ≤ Tagged.level n (depth n (M n)) (M n) := by
  filter_upwards [h.many (fun n => P n*(4096*(n+3))) (by fun_prop),
    h.many (fun _ => 1) (by fun_prop), h.thin (fun _ => 2) (by fun_prop)] with n hn hm ht
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4096*(n+3))).mpr
  exact hn.trans (Nat.le_mul_of_pos_left _ (depth_spec hm ht).1)

end Coherent.Tagged

end QGCT.Masking
