module

public import QGCT.Masking.QueryTaggedFit

/-!
# Counting the affected hidden tuples

An edit set of size m changes the parity labels of at least m times
the number of choices for the other c−1 positions. All changed tuples
lie in a common monitoring set determined by any envelope of the edits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples)
open Cycles (row row_sign)

variable {n c : ℕ} {u u' : BooleanFunction n} {T : Finset (BitString n)}

def marked (u : BooleanFunction n) (a : Tuples n c) := row u c a (origin n)

theorem label_eq (u : BooleanFunction n) (a : Tuples n c) : label u a = sign (marked u a) := by
  rw [marked,row_sign,label]
  exact prod_congr rfl fun i _ => by rw [translates,shift_comm,shift_origin]

def changed (u u' : BooleanFunction n) (c : ℕ) :=
  univ.filter fun a : Tuples n c => marked u a ≠ marked u' a

def pool (T : Finset (BitString n)) (c : ℕ) :=
  (univ : Finset (Fin c)).biUnion (fun i => univ.filter fun a : Tuples n c => a i ∈ T)

def Confined (T : Finset (BitString n)) (u' u : BooleanFunction n) :=
  ∀ x, u' x ≠ u x → x ∈ T

theorem Confined.subset (h : Confined T u' u) (c : ℕ) : changed u u' c ⊆ pool T c := by
  intro a ha
  by_contra hn
  apply (mem_filter.mp ha).2
  apply sign_injective
  rw [← label_eq,← label_eq,label,label]
  apply prod_congr rfl
  intro i _
  by_contra he
  exact hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,
    h (a i) (fun e => he (congrArg sign e.symm))⟩⟩)

theorem pool_card (T : Finset (BitString n)) (c : ℕ) :
    #(pool T c) ≤ c*(#T*(2^n)^(c-1)) := by
  have he (i : Fin c) : #{a : Tuples n c | a i ∈ T} = #T*(2^n)^(c-1) := by
    let F := fun (j : Fin c) x => if j = i then if x ∈ T then 1 else (0:ℕ) else 1
    have ht (a : Tuples n c) : ∏ j, F j (a j) = if a i ∈ T then 1 else 0 := by
      rw [prod_eq_single_of_mem i (mem_univ _)]
      · simp [F]
      intro j _ hj
      simp [F,hj]
    have hh := Fintype.prod_sum F
    simp only [ht,sum_boole,Nat.cast_id] at hh
    rw [← hh,← mul_prod_erase _ _ (mem_univ i)]
    have hh' (j) (hj : j ∈ univ.erase i) : ∑ x, F j x = 2^n := by
      simp [F,(mem_erase.mp hj).1,BitString]
    rw [prod_congr rfl hh']
    simp [F,card_erase_of_mem]
  apply card_biUnion_le.trans
  simp [he]

theorem changed_exact (u u' : BooleanFunction n) (c : ℕ) :
    2*(#(changed u u' c):ℝ) = (2^n)^c*(1-Dense.bias u' u ^ c) := by
  have hh (a : Tuples n c) :
      corr u' u a = 1-2*(if marked u a ≠ marked u' a then 1 else 0) := by
    rw [corr,prod_mul_distrib,← label,← label,label_eq,label_eq]
    cases marked u a <;> cases marked u' a <;> norm_num [sign]
  have ht := corr_sum u' u c
  simp only [hh,sum_sub_distrib,← mul_sum,sum_boole] at ht
  have hc : (Fintype.card (Tuples n c):ℝ) = (2^n)^c := by simp [Tuples,BitString]
  rw [hc,sum_const,card_univ,nsmul_eq_mul,hc] at ht
  unfold changed
  linarith only [ht]

theorem changed_lower (hc : 0 < c) (he : 2*edits u' u ≤ 2^n) :
    edits u' u * (2^n)^(c-1) ≤ #(changed u u' c) := by
  have hp : 0 ≤ Dense.bias u' u := by
    rw [Dense.bias_edits,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast he
  have hl : Dense.bias u' u ≤ 1 := by
    rw [Dense.bias_edits]
    exact sub_le_self _ (by positivity)
  have ht : ((2:ℝ)^n)^c*(1-Dense.bias u' u) ≤ 2*(#(changed u u' c):ℝ) := by
    rw [changed_exact]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_of_le_one hp hl hc.ne') _)
      (by positivity)
  rw [Dense.bias_edits,sub_sub_cancel,
    show ((2:ℝ)^n)^c = (2^n)^(c-1)*2^n by rw [← pow_succ, Nat.sub_add_cancel hc]] at ht
  field_simp at ht
  exact_mod_cast (show (edits u' u:ℝ)*(2^n)^(c-1) ≤ #(changed u u' c) by linarith only [ht])

theorem signal_sub (P : BooleanFunction n → ℝ) (u u' v : BooleanFunction n) (c : ℕ) :
    signal P u v c - signal P u' v c =
      2*((#(changed u u' c):ℝ)-∑ a ∈ changed u u' c, deficit P (marked u a) (row v c a)) := by
  have he (a : Tuples n c) :
      label u a * P (row v c a) - label u' a * P (row v c a) =
      2 * (if marked u a ≠ marked u' a then 1-deficit P (marked u a) (row v c a) else 0) := by
    rw [label_eq,label_eq,deficit]
    cases marked u a <;> cases marked u' a <;> simp [sign] <;> ring
  rw [signal,signal,← sum_sub_distrib]
  simp only [he,← mul_sum,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,changed]

end Coherent.Tagged

end QGCT.Masking
