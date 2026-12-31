module

public import QGCT.Catalog.SATWitnessGame

/-!
# Quantitative witness versus rectangle tradeoffs

A one-sided test with no false acceptances incurs only an additive
witness term. At soundness one third, twice the witness length plus
a constant suffices for the acceptance power argument.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Witness

open Parity

variable {r j a g q : ℕ}

variable {W I : Type} [Fintype W] [Fintype I] {v : ℝ}
  {u : W → I → Point d → ℝ}

variable [Nonempty I]

theorem Test.capacity (H : Test j v u) (hv : 0 ≤ v) (hd : 2 ≤ d)
    (ha : 2*(a+j*r) ≤ d) :
    (1:ℝ)/4 ≤ loss (Fintype.card W) r v + slack (Fintype.card W) r a := by
  let n := (Fintype.card I : ℝ)
  let l := loss (Fintype.card W) r v
  let s := slack (Fintype.card W) r a
  have hs := sum_le_sum (s := univ) fun z _ => H.point hv r z
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hn : 0 < n := by unfold n; positivity
  have hp := population_pos d
  have hh : n * ∑ z : Point d, yes z ≤ n*population d*s + population d*(n*l) :=
    hs.trans (add_le_add_left (H.total ha) _)
  apply le_of_mul_le_mul_left _ (mul_pos hn hp)
  change n*population d*(1/4) ≤ n*population d*(l+s)
  nlinarith only [hh,mul_le_mul_of_nonneg_left (many hd) hn.le]

theorem slack_bound {N : ℕ} (h : N ≤ 2^g) (r : ℕ) :
    slack N r (g+4+r) ≤ 1/16 := by
  have hn : (N:ℝ) ≤ 2^g := by exact_mod_cast h
  unfold slack
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [pow_add,pow_add]
  field_simp
  norm_num

theorem loss_bound {N : ℕ} (h : N ≤ 2^g) :
    loss N (2*(g+4)) (1/3) ≤ 1/16 := by
  have hn : (N:ℝ) ≤ 2^g := by exact_mod_cast h
  unfold loss
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  have hh : (8:ℝ)^(g+4) ≤ 9^(g+4) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by norm_num),one_mul,pow_mul,pow_mul]
  calc
    _ = (8:ℝ)^(g+4) := by
      rw [show (8:ℝ) = 2*2^2 by norm_num,mul_pow,pow_add (2:ℝ) g 4]
      ring
    _ ≤ 9^(g+4) := hh
    _ = _ := by norm_num

theorem Test.one_sided (H : Test j 0 u) (hw : Fintype.card W ≤ 2^g) :
    d < 2*(g+5+j) := by
  by_contra! hn
  have hh := H.capacity (by norm_num) (by omega)
    (show 2*(g+4+1+j*1) ≤ d by omega)
  have hl : loss (Fintype.card W) 1 0 = 0 := by simp [loss]
  linarith [slack_bound hw 1]

theorem Test.two_sided (H : Test j (1/3) u) (hw : Fintype.card W ≤ 2^g) :
    d < (g+4)*(4*j+6) := by
  by_contra! hn
  have hh := H.capacity (by norm_num) (by nlinarith)
    (show 2*(g+4+2*(g+4)+j*(2*(g+4))) ≤ d by nlinarith)
  linarith [slack_bound hw (2*(g+4)),loss_bound hw]


end Witness

end QGCT.Catalog.Split
