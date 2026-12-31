module

public import QGCT.Spans.Index

/-!
# Selecting a small subspace for arbitrary nonnegative row weights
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

def gap (C D : Code n) (T : I → Finset (BitString n)) (w : I → ℝ) :=
  ∑ i, w i * excess C D (T i)

theorem choose_direction (C D : Code n) (T : I → Finset (BitString n))
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ u ∈ C.words, 2 * gap C (extend D u) T w ≤ gap C D T w := by
  let F (u : C.words) := gap C (extend D u.val) T w
  obtain ⟨u,_,hu⟩ := exists_min_image univ F univ_nonempty
  have hh : F u ≤ (draw C).mean F := by
    exact ((draw C).const _).symm.le.trans ((draw C).mono fun a => hu a (mem_univ _))
  refine ⟨_,u.property,(mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_⟩
  unfold F gap
  rw [Law.sum (draw C) univ (fun i a => w i * excess C (extend D a.val) (T i)),mul_sum]
  apply sum_le_sum
  intro i _
  rw [Law.scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (halve C D (T i)) (hw i)

theorem size_inc (D : Code n) (g : BooleanFunction n) :
    (extend D g).words.ncard ≤ 2*D.words.ncard := by
  rw [two_mul]
  exact Set.ncard_union_le _ _ |>.trans
    (Nat.add_le_add_left (Set.ncard_image_le (f := plus g)) _)

theorem choose_many (C : Code n) (T : I → Finset (BitString n))
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    ∃ D : Code n, D.words ⊆ C.words ∧ D.words.ncard ≤ 2^d ∧
      2^d * gap C D T w ≤ gap C (groundCode n) T w := by
  induction d with
  | zero =>
    refine ⟨groundCode n,?_,?_,by simp⟩
    · exact Set.singleton_subset_iff.mpr C.zero
    simp [groundCode]
  | succ d ih =>
    obtain ⟨D,hd,he,hh⟩ := ih
    obtain ⟨u,hu,hs⟩ := choose_direction C D T hw
    refine ⟨extend D u,inside hd hu,(size_inc D u).trans ?_,?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul_left _ he
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans hh

theorem select (C : Code n) {T : I → Finset (BitString n)} {w : I → ℝ}
    (ht : ∀ i, 0 < w i → count C (T i) ≤ 2^k) (hw : ∀ i, 0 ≤ w i) :
    ∃ D : Code n, D.words ⊆ C.words ∧ D.words.ncard ≤ 2^(k+1) ∧
      2 * gap C D T w ≤ ∑ i, w i := by
  obtain ⟨D,hd,he,hh⟩ := choose_many C T hw (k+1)
  refine ⟨D,hd,he,le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℝ)^k)⟩
  rw [← mul_assoc,← pow_succ,mul_sum]
  apply hh.trans
  exact sum_le_sum fun i _ => by
    rw [mul_comm ((2:ℝ)^k)]
    rcases (hw i).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (excess_small (ht i h) (groundCode n)) (hw i)

end QGCT.Spans
