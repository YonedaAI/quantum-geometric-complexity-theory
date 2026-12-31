module

public import QGCT.Spans.Maximum

/-!
# Summing the sparse extension bounds through all dyadic scales
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

theorem reward_le (r : Row n) (hk : r.points.card ≤ k) (hp : 0 < k) (C : Code n) :
    (depth C r.points:ℝ) * reward k r ≤ target r / 2 := by
  have ht : (depth C r.points:ℝ) ≤ k := by exact_mod_cast (depth_le C r.points).trans hk
  refine (mul_le_mul_of_nonneg_right ht (reward_pos k r)).trans ?_
  unfold reward
  exact le_of_eq (by field_simp)

theorem last_score (r : Row n) (hk : r.points.card ≤ k) (hp : 0 < k)
    (h : Eligible m r) (hc : Linear C) :
    score k 0 r C ≤ target r / 2 := by
  suffices weightAt 0 C r.points * unpaid r C ≤ 0 by
    unfold score
    linarith [reward_le r hk hp C]
  by_cases hh : load C r.points = 0
  · exact mul_nonpos_of_nonneg_of_nonpos (wt_pos _ _ _) (sub_nonpos.mpr ((h C hc).2 hh))
  have hl : (1:ℝ) ≤ load C r.points := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
  have he : weightAt 0 C r.points = 0 := by
    simp [weightAt,massAt,scale,hl]
  rw [he,zero_mul]

def sumTarget (p : Model n I) := ∑ i, target (p.row i)

theorem telescope (p : Model n I) (h : ∀ i, Eligible m (p.row i))
    (hk : ∀ i, (p.row i).points.card ≤ k) (hp : 0 < k) (d : ℕ) :
    ∀ C : Code n, Linear C →
    aggregate p k d C ≤ sumTarget p / 2 + d * (1280*(k:ℝ)*2^m) := by
  induction d with
  | zero =>
    intro C hc
    rw [Nat.cast_zero,zero_mul,add_zero,sumTarget,Finset.sum_div]
    exact sum_le_sum fun i _ => last_score (p.row i) (hk i) hp (h i) hc
  | succ d ih =>
    intro C hc
    obtain ⟨D,hd⟩ := attains p k (d+1)
    refine ((hd.2 C hc).trans (retreat p h hp hd)).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add (ih D hd.1) le_rfl

theorem large_scale (r : Row n) (k : ℕ) (hn : 4*n ≤ 2^d) (C : Code n) :
    (3/4) * unpaid r C ≤ score k d r C := by
  have hh : load C r.points ≤ n := by
    simpa [load] using card_le_univ (outside C r.points)
  have he : massAt d C r.points ≤ 1/4 := by
    have ht : 4*(load C r.points:ℝ) ≤ scale d := by
      unfold scale
      exact_mod_cast (Nat.mul_le_mul_left 4 hh).trans hn
    rw [massAt,div_le_iff₀ (scale_pos d)]
    linarith
  have hu : 3/4 ≤ weightAt d C r.points :=
    le_trans (by linarith : (3:ℝ)/4 ≤ 1 - massAt d C r.points) (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right hu (unpaid_pos r C)).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (reward_pos k r)))

theorem start_cost (p : Model n I) :
    sumTarget p ≤ (∑ i, unpaid (p.row i) (groundCode n)) + 1 := by
  have hh : base (groundCode n) ⊆ insert (fun _ => false) (inputs n) := by
    rintro _ (ha|ha)
    · exact Set.mem_insert_of_mem _ ha
    exact Set.mem_insert_iff.mpr (Or.inl ha)
  have hn := ((p.fee univ).mono hh).trans
    ((p.fee univ).step _ (.const false) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j))
  simp only [Model.fee] at hn
  simp only [sumTarget,target,unpaid,sum_sub_distrib]
  linarith

theorem clipped_estimate (p : Model n I) (h : ∀ i, Eligible m (p.row i))
    (hk : ∀ i, (p.row i).points.card ≤ k) (hp : 0 < k) (hn : 4*n ≤ 2^d) :
    sumTarget p ≤ 3 + 5120*d*(k:ℝ)*2^m := by
  have he : Linear (groundCode n) := Set.singleton_subset_iff.mpr (linear n).zero
  have hh := telescope p h hk hp d _ he
  have hu := sum_le_sum (s := univ) fun i _ => large_scale (p.row i) k hn (groundCode n)
  rw [← mul_sum] at hu
  unfold aggregate at hh
  linarith only [start_cost p,hu,hh]

end QGCT.Spans
