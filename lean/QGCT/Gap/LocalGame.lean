module

public import QGCT.Gap.Profiles
public import QGCT.Moments.Game

/-!
# A majority response forced by consistency on d rows

Suppose each d-tuple has a common responding column. If the number
of columns is at most 2^(d−1), each positive weighting of the rows
has a responder agreeing on more than half the weight by an explicit
margin. Otherwise d greedily chosen rows would eliminate all columns.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Moments

variable {I J : Type*} [Fintype I] [Nonempty I] {R : I → J → Prop} {w : I → ℝ}
  {σ : ℝ} {n d : ℕ}

def weight (R : I → J → Prop) (w : I → ℝ) (j : J) :=
  ∑ i, w i * (if R i j then 1 else 0)

theorem thin (hw : ∀ i, 0 < w i)
    (h : ∀ j, weight R w j ≤ σ * ∑ i, w i) (S : Finset J) :
    ∃ i, ((S.filter (R i)).card : ℝ) ≤ σ * S.card := by
  have he : ∑ i, w i * ((S.filter (R i)).card : ℝ) = ∑ j ∈ S, weight R w j := by
    unfold weight
    rw [sum_comm (s := S)]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,sum_boole]
  by_contra! hn
  have hs := sum_lt_sum_of_nonempty univ_nonempty
    (fun i _ => mul_lt_mul_of_pos_left (hn i) (hw i))
  have hh := sum_le_sum (s := S) (fun j _ => h j)
  rw [he,← sum_mul] at hs
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hs,hh]

theorem thin_many (hw : ∀ i, 0 < w i) (hσ : 0 ≤ σ)
    (h : ∀ j, weight R w j ≤ σ * ∑ i, w i) (S : Finset J) (d : ℕ) :
    ∃ (x : Fin d → I) (U : Finset J), (U.card : ℝ) ≤ σ^d * S.card ∧
      ∀ j ∈ S, (∀ i, R (x i) j) → j ∈ U := by
  induction d generalizing S with
  | zero => exact ⟨Fin.elim0,S,by simp⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := thin hw h S
    obtain ⟨x,U,hu,he⟩ := ih (S.filter (R i))
    refine ⟨Fin.cons i x,U,?_,fun j hj hh => ?_⟩
    · rw [pow_succ,mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left hi (pow_nonneg hσ _))
    apply he j (mem_filter.mpr ⟨hj,by simpa using hh 0⟩)
    exact fun t => by simpa using hh t.succ

def margin (d : ℕ) : ℝ := 1/(4*((d : ℝ)+1))

theorem margin_pos (d : ℕ) : 0 < margin d := by unfold margin; positivity

theorem margin_small (d : ℕ) : 2 * d * margin d < 1 := by
  unfold margin
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem margin_power (d : ℕ) : (1+margin d)^d < 2 := by
  have hs (k : ℕ) (hk : k ≤ d) : (1+margin d)^k ≤ 1+2*k*margin d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := ih (by omega)
      have hk' : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
      have hu : 2*k*margin d ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_right hk' (margin_pos d).le,margin_small d]
      rw [pow_succ,Nat.cast_succ]
      apply (mul_le_mul_of_nonneg_right ht (by have := margin_pos d; positivity)).trans
      linarith only [mul_le_mul_of_nonneg_right hu (margin_pos d).le]
  linarith only [hs d le_rfl,margin_small d]

variable [Fintype J]

theorem weighted_response (hc : 2*Fintype.card J ≤ 2^d)
    (h : ∀ x : Fin d → I, ∃ j, ∀ i, R (x i) j)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ j, ((1+margin d)/2) * (∑ i, w i) < weight R w j := by
  by_contra! hn
  obtain ⟨x,U,hu,he⟩ := thin_many hw (by have := margin_pos d; positivity) hn univ d
  obtain ⟨j,hj⟩ := h x
  have hp : 1 ≤ (U.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨j,he j (mem_univ _) hj⟩
  rw [card_univ,div_pow,div_mul_eq_mul_div] at hu
  have hq := (le_div_iff₀ (by positivity : (0 : ℝ) < 2^d)).mp (hp.trans hu)
  have hc' : 2 * (Fintype.card J : ℝ) ≤ 2^d := by exact_mod_cast hc
  have hj' : 0 < (Fintype.card J : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty J from ⟨j⟩)
  linarith only [hq,hc',mul_lt_mul_of_pos_right (margin_power d) hj']

def loss (R : I → J → Prop) (i : I) (j : J) : ℝ :=
  if R i j then -1 else 1

theorem game_response (hc : 2*Fintype.card J ≤ 2^d)
    (h : ∀ x : Fin d → I, ∃ j, ∀ i, R (x i) j) :
    Game.Responds (loss R) (-margin d) := by
  intro w hw
  obtain ⟨j,hj⟩ := weighted_response hc h w hw
  have he : ∑ i, w i * loss R i j = (∑ i, w i) - 2 * weight R w j := by
    rw [weight,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold loss
    split <;> ring
  exact ⟨j,by rw [he]; linarith only [hj]⟩

end QGCT.Gap.Slices
