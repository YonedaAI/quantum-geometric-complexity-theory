module

public import QGCT.Spans.Clip

/-!
# The truncated price saturates on sufficiently many linear patterns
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

variable {S : Pool n}

theorem via_average (p : Model n I) (hs : inputs n ⊆ S) (m k : ℕ) (i : I) :
    target ((clipped p S m k).row i) = limit m k (p.row i) S := by
  let r := p.row i
  have hu : average r S ≤ r.value Set.univ - r.value S :=
    Law.le_const _ fun _ => sub_le_sub (r.mono (Set.subset_univ _)) le_rfl
  have hl := (limit_le m k r S).trans hu
  change target (clip r S (limit m k r S)) = _
  rw [target,clip_lower r hs (show 0 ≤ limit m k r S from le_max_left _ _),sub_zero]
  simp only [clip,Set.univ_union,min_eq_left hl]
  rfl

theorem finishes (r : Row n) (S : Pool n) {t : ℝ} (ht : t ≤ spent r S C) :
    (clip r S t).value Set.univ ≤ (clip r S t).value (base C) :=
  le_min (min_le_left _ _) ((min_le_left _ _).trans ht)

theorem enough (r : Row n) (hs : inputs n ⊆ S) (hk : r.points.card ≤ k) (hc : Linear C)
    (hh : 2^m ≤ count C r.points) :
    limit m k r S ≤ spent r S C := by
  have hu := (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^m ≤ count C r.points by exact_mod_cast hh)
    (le_max_left 0 (average r S - spent r S C))).trans (omission r hs hk hc)
  rw [mul_comm,← le_div_iff₀ (by positivity)] at hu
  have he : average r S - spent r S C ≤ discount m k r S :=
    (le_max_right _ _).trans hu
  exact max_le (spent_pos _ _ _) (by linarith)

theorem eligible (r : Row n) (hs : inputs n ⊆ S) (hk : r.points.card ≤ k) (m : ℕ) :
    Eligible m (clip r S (limit m k r S)) := by
  intro C hc
  constructor
  · rcases le_total (count C r.points) (2^m) with h|h
    · exact Or.inl h
    exact Or.inr (finishes _ _ (enough r hs hk hc h))
  intro h
  apply finishes
  exact (limit_le _ _ _ _).trans (Law.le_const _ fun x =>
    spent_covers r S (everywhere h x.property))

theorem restore (p : Model n I) (hs : inputs n ⊆ S) (m k : ℕ) :
    ∑ i, average (p.row i) S ≤ sumTarget (clipped p S m k) + 4^k * 4 / 2^m := by
  simp only [sumTarget,via_average p hs]
  have hh (i : I) : average (p.row i) S ≤
      limit m k (p.row i) S + discount m k (p.row i) S :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  refine (sum_le_sum (s := univ) fun i _ => hh i).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  unfold discount
  rw [← Finset.sum_div,← mul_sum]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bill_le p hs) (by positivity)) (by positivity)

def sparseBound (k m d : ℕ) : ℝ :=
  3 + 5120*d*(k:ℝ)*2^m + 4^k * 4 / 2^m

theorem uniform_wire (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hp : 0 < k) (hn : 4*n ≤ 2^d) (hs : inputs n ⊆ S) (m : ℕ) :
    ∑ i, average (p.row i) S ≤ sparseBound k m d :=
  (restore p hs m k).trans (add_le_add
    (clipped_estimate _ (fun i => eligible (p.row i) hs (hk i) m) hk hp hn) le_rfl)

end QGCT.Spans
