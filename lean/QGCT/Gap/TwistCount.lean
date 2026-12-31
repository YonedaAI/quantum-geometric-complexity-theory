module

public import QGCT.Gap.DenRound

/-!
# Counting short descriptions of signed rounding errors

A vector with small total absolute error has few possible
values, by summing geometric weights independently over its
positive and negative parts.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

abbrev Steps (r : ℕ) := 16*r+1

abbrev Places (k : ℕ) := Fin k ⊕ Fin k

abbrev Array (k r : ℕ) := Places k → Fin (r+1)

def weight (v : Array k r) := ∑ i, (v i).val

abbrev Short (k r : ℕ) := {v : Array k r // weight v ≤ r}

theorem series (r : ℕ) :
    ∑ i : Fin (r+1), (1/16:ℚ)^i.val ≤ 16/15 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1/16:ℚ)^i)]
  have h := geom_sum_mul (1/16:ℚ) (r+1)
  have hp : 0 ≤ (1/16:ℚ)^(r+1) := by positivity
  linarith

theorem mass (k r : ℕ) :
    ∑ v : Array k r, (1/16:ℚ)^weight v ≤ (16/15:ℚ)^(2*k) := by
  have h := Fintype.prod_sum (κ:=fun _ : Places k => Fin (r+1))
    (fun _ i => (1/16 : ℚ)^i.val)
  simp only [prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_sum,Fintype.card_fin,
    ← two_mul] at h
  unfold weight
  rw [← h]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (series r) _

theorem short_mass (k r : ℕ) :
    (Fintype.card (Short k r) : ℚ) * (1/16:ℚ)^r ≤ (16/15:ℚ)^(2*k) := by
  let s := univ.filter fun v : Array k r => weight v ≤ r
  have hc : Fintype.card (Short k r) = s.card := Fintype.card_subtype _
  rw [hc,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (le_trans (sum_le_univ_sum_of_nonneg
    (s:=s) (fun v => show 0 ≤ (1/16:ℚ)^weight v by positivity)) (mass k r))
  exact sum_le_sum fun v hv =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hv).2

theorem short_count (hr : 0 < r) : Fintype.card (Short (Steps r) r) ≤ 2^(8*r) := by
  have he : 2 * Steps r ≤ 34*r := by unfold Steps; omega
  have h₁ : (16/15:ℚ)^(2 * Steps r) ≤ (16/15:ℚ)^(34*r) :=
    pow_le_pow_right₀ (by norm_num) he
  have h₂ : (16/15:ℚ)^(34*r) ≤ 16^r := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hs := (short_mass (Steps r) r).trans (h₁.trans h₂)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hs
  have h₃ : (16:ℚ)^r * 16^r = 2^(8*r) := by rw [← mul_pow,pow_mul]; norm_num
  exact_mod_cast hs.trans_eq h₃

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
