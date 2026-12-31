module

public import QGCT.Masking.QueryDenseIncidence

/-!
# The panel bound for arbitrary powers and perturbations

Even granting a different row power at each coherent test, a panel
that separates every r-edit challenger outside a small exceptional
set pays total weighted squared queries over gap of order N/r.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise
open scoped Classical

namespace Coherent.Dense

variable {n m b r s p k : ℕ} {I : Type*} [Fintype I] {g : BooleanFunction n}
    {C : Set (BooleanFunction n)} (P : Panel n I) (cycles : I → ℕ)

def work (P : Panel n I) (cycles : I → ℕ) :=
  ∑ i, (cycles i:ℝ)*(P.queries i:ℝ)^2 / P.gap i

def charge (P : Panel n I) (cycles : I → ℕ) (g f : BooleanFunction n) :=
  ∑ i, distance (P.test i) (cycles i) g f / P.gap i

def hits (P : Panel n I) (cycles : I → ℕ) (g f : BooleanFunction n) :=
  ∃ i, P.gap i ≤ distance (P.test i) (cycles i) g f

theorem distance_nonneg (E : Experiment n k) (c : ℕ) (g f : BooleanFunction n) :
    0 ≤ distance E c g f := by unfold distance; positivity

theorem charge_nonneg (g f : BooleanFunction n) : 0 ≤ charge P cycles g f :=
  sum_nonneg fun i _ => div_nonneg (distance_nonneg ..) (P.positive i).le

theorem charge_hit {f : BooleanFunction n} (h : hits P cycles g f) :
    1 ≤ charge P cycles g f := by
  obtain ⟨i,hi⟩ := h
  exact ((one_le_div (P.positive i)).mpr hi).trans
    (single_le_sum (f := fun j => distance (P.test j) (cycles j) g f / P.gap j)
      (fun j _ => div_nonneg (distance_nonneg ..) (P.positive j).le) (mem_univ i))

theorem charged (g : BooleanFunction n) (hm : 0 < m) :
    2^n * (∑ f ∈ sphere g m, charge P cycles g f) ≤
      8 * m * ((2^n).choose m : ℝ) * work P cycles := by
  unfold charge work
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_div,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.positive i).le
  exact (sensitivity (P.test i) g (cycles i) hm).trans_eq (by ring)

theorem panel_bound (hm : 0 < m)
    (h : ∀ f, edits f g = m → f ∉ C → hits P cycles g f) :
    2^n * (((2^n).choose m : ℝ) - (C.ncard:ℝ)) ≤
      8 * m * ((2^n).choose m : ℝ) * work P cycles := by
  apply le_trans _ (charged P cycles g hm)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F := sphere g m \ C.toFinset
  have hh : ((2^n).choose m : ℝ) ≤ #F + (C.ncard:ℝ) := by
    rw [← sphere_card g m,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card]
    exact_mod_cast (card_le_card_sdiff_add_card (s := sphere g m) (t := C.toFinset))
  apply (sub_le_iff_le_add.mpr hh).trans
  rw [show (#F:ℝ) = ∑ _ ∈ F, (1:ℝ) by simp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := C.toFinset))
    (fun f _ _ => charge_nonneg P cycles g f))
  apply sum_le_sum
  intro f hf
  obtain ⟨hs,hc⟩ := mem_sdiff.mp hf
  exact charge_hit P cycles (h f (mem_filter.mp hs).2 (by simpa using hc))

theorem blind (g : BooleanFunction n) (hc : C.ncard ≤ 2^k) (hk : k < b*m) (hb : 2^b*m ≤ 2^n)
    (hp : 16*m*work P cycles < 2^n) :
    ∃ f, edits f g = m ∧ f ∉ C ∧ ∀ i, distance (P.test i) (cycles i) g f < P.gap i := by
  have hl : 2^(k+1) ≤ (2^n).choose m := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
    rw [pow_mul]
    exact blocks_choose (by positivity) hb
  have hu : 2*C.ncard ≤ (2^n).choose m := by
    rw [pow_succ'] at hl
    exact (Nat.mul_le_mul_left 2 hc).trans hl
  have hm : 0 < m := by by_contra! hm; simp [Nat.eq_zero_of_le_zero hm] at hk
  by_contra! h
  have hh := panel_bound P cycles (C := C) (g := g) hm (fun f hf hu => h f hf hu)
  have ha : (2:ℝ)*C.ncard ≤ (2^n).choose m := by exact_mod_cast hu
  apply hp.not_ge
  apply le_of_mul_le_mul_right _ (by exact_mod_cast ((by positivity : 0 < 2^(k+1)).trans_le hl) :
    (0:ℝ) < (2^n).choose m)
  linarith only [hh,mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 2^n)]

theorem contained (C : Set (BooleanFunction n))
    (u : (BitString n × Bool) → BooleanFunction n → BooleanFunction n)
    {j : BitString n × Bool} {f v : BooleanFunction n} (hv : v ∈ C) (he : edits f (u j v) ≤ r) :
    f ∈ buffer C u r :=
  mem_biUnion.mpr ⟨(j,v),mem_product.mpr ⟨mem_univ _,Set.mem_toFinset.mpr hv⟩,
    neighborhood_mem _ _ he⟩

theorem robust (g : BooleanFunction n) (hc : circuitBits n s ≤ k) (hp : classExponent n p ≤ k)
    (hk : n+1+(k+1)+(n+1)*r < b*m) (hb : 2^b*m ≤ 2^n)
    (hP : 16*m*work P cycles < 2^n) :
    ∃ f, edits f g = m ∧ HardBall f s p r ∧
      ∀ i, distance (P.test i) (cycles i) g f < P.gap i := by
  have hd : Fintype.card (BitString n × Bool) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,rows,Fintype.card_bool,pow_succ]
  let u := fun (j : BitString n × Bool) h => Variant h j.1 j.2
  obtain ⟨f,hf,hu,hi⟩ := blind P cycles g (buffer_card _ u (both_count hc hp) hd) hk hb hP
  refine ⟨f,hf,fun a c v he => ?_,hi⟩
  rw [variant_edits] at he
  have hh : v ∉ {w : BooleanFunction n | Moments.Small s w} ∪ {w | Cheap p w} := by
    intro hv
    exact hu (contained _ u (j := (a,c)) hv he)
  exact ⟨lt_of_not_ge (fun h => hh (Or.inl h)),lt_of_not_ge (fun h => hh (Or.inr h))⟩

end Coherent.Dense

end QGCT.Masking
