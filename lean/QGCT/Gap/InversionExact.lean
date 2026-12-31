module

public import QGCT.Gap.RankCarry
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Exact batch cost of Markov inversion

For every system, every positive batch size N and decrease h, the
cost is N m + ceil(N t/B), where m=floor(log₂(h+1)), t=h+1−2^m
and B=max(1,ceil(h/2)). This holds at N=0 as well.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Voting

variable {n m h N q : ℕ} {S : Pool n}

def inversionCost (S : Pool n) (N : ℕ) := Batch.cost (inversionRules n) ∅ S N

theorem rank_batch_upper {r : BitString n → ℕ} (hm : Monotone r) (ht : RankFits r S)
    (hl : ∀ x, r x ≤ h) (hq : N * excess h ≤ q * slots h) :
    inversionCost S N ≤ N*level h + q := by
  cases N with
  | zero =>
    have ht : Run (inversionRules n) (0 • {∅}) (0 • {S}) 0 := by
      simp only [zero_nsmul]
      exact .refl _
    exact (cost_le ht).trans (Nat.zero_le _)
  | succ N =>
    obtain ⟨A,ha,j,c,hj,hc,hu⟩ := carry_many hm hl ht N
    have hb := slots_pos h
    rw [inversionCost]
    have hf {e : ℕ} (he : Run (inversionRules n) {carry r A} {S} e) :
        Batch.cost (inversionRules n) ∅ S (N+1) ≤ c+e := by
      apply cost_le
      rw [succ_nsmul ({S} : Multiset (Pool n))]
      exact hu.trans (he.left _)
    by_cases he : A = ∅
    · have hu : j ≤ q := Nat.le_of_mul_le_mul_right (by omega) hb
      have hw : Run (inversionRules n) {carry r A} {S} 0 := by
        simpa only [he,carry,coe_empty] using finish_empty hm ht
      exact (hf hw).trans (by omega)
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp he)
    have hu : j < q := Nat.lt_of_mul_lt_mul_right (a := slots h) (by omega)
    obtain ⟨e,he,hw⟩ := finish_holes hm ht (even_mem ha)
    exact (hf hw).trans (by omega)

theorem sharp_batch_upper (heq : decrease (panel S) = h)
    (hq : N * excess h ≤ q * slots h) : inversionCost S N ≤ N*level h + q := by
  let r := decreaseTo (panel S)
  have hr := isDescentRank_decreaseTo (panel S)
  have hm : Monotone r := fun _ _ h => hr.monotone h
  have ht : RankFits r S := fun _ _ hxy he => panel_le.mp (hr.preserves_eq hxy he)
  have hl (x) : r x ≤ h := (decreaseTo_le_decrease _ x).trans heq.le
  exact rank_batch_upper hm ht hl hq

theorem inversion_exact (heq : decrease (panel S) = h) (N : ℕ) :
    inversionCost S N = N*level h + (N*excess h) ⌈/⌉ slots h := by
  have hb := slots_pos h
  apply le_antisymm
  · apply sharp_batch_upper heq
    rw [mul_comm _ (slots h)]
    exact (ceilDiv_le_iff_le_mul hb).mp le_rfl
  have hh := sharp_batch_lower heq N
  have hm : N*level h ≤ inversionCost S N :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hh) hb
  have ht : (N*excess h) ⌈/⌉ slots h ≤ inversionCost S N - N*level h := by
    rw [ceilDiv_le_iff_le_mul hb,mul_comm (slots h),Nat.sub_mul,inversionCost]
    omega
  omega

theorem markov_batch_exact (F : BitString n → BitString m) (N : ℕ) :
    inversionCost (coordinates F) N =
      N * level (decrease F) + (N * excess (decrease F)) ⌈/⌉ slots (decrease F) :=
  inversion_exact (decrease_coordinates F) N

theorem inversion_multiple (heq : decrease (panel S) = h) (j : ℕ) :
    inversionCost S (j*slots h) = j * (level h * slots h + excess h) := by
  rw [inversion_exact heq,mul_add,show j*slots h*level h = j*(level h*slots h) by ring]
  congr 1
  apply eq_of_forall_ge_iff
  intro c
  rw [ceilDiv_le_iff_le_mul (slots_pos h),
    show j*slots h*excess h = slots h*(j*excess h) by ring]
  exact ⟨fun hq => Nat.le_of_mul_le_mul_left hq (slots_pos h),Nat.mul_le_mul_left _⟩

theorem inversion_attained (heq : decrease (panel S) = h) :
    ∃ p : SubmodPrice n (slots h), NotOnly p ∧ p.value S = level h*slots h + excess h ∧
      Run (inversionRules n) (slots h • {∅}) (slots h • {S}) (p.value S) ∧
      Optimal (inversionRules n) ∅ S (score p) := by
  obtain ⟨p,hp,he⟩ := capped_certificate heq
  have hc : inversionCost S (slots h) = p.value S := by
    simpa only [one_mul,he] using inversion_multiple heq 1
  have hu : Run (inversionRules n) (slots h • {∅}) (slots h • {S}) (p.value S) :=
    hc ▸ cost_spec (weighted_access notCost n) S (slots h)
  refine ⟨p,hp,he,hu,hp.feasible (slots_pos h),0,slots h,p.value S,slots_pos h,
    by simpa only [zero_add] using hu,?_⟩
  rw [score_empty,sub_zero,score,mul_div_cancel₀ _ (Nat.cast_pos.mpr (slots_pos h)).ne']

theorem markov_rate_exact (F : BitString n → BitString m) :
    rate (inversionRules n) ∅ (coordinates F) =
      (level (decrease F) : ℝ) + (excess (decrease F) : ℝ) / slots (decrease F) := by
  obtain ⟨p,_,he,_,ho⟩ := inversion_attained (decrease_coordinates F)
  rw [ho.rate_eq (weighted_access notCost n),score_empty,sub_zero,score_cast,he,
    Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (slots_pos _)).ne']

end QGCT.Gap.Slices
