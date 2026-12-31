module

public import QGCT.Masking.ConditionedDerivative

/-!
# Weighted conditioning on translated rows

The comparison mass divided by the weight of the identity translation
on the target side replaces the size of the full cube. Weights can be
arbitrary nonnegative reals, and the two sets of weights may differ.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting

namespace Weighted

variable {n k m B : ℕ} {f g : BooleanFunction n} {S T : BitString n → ℝ}

def entry (f : BooleanFunction n) (W : BitString n → ℝ)
    (xs : Fin m → BitString n) : ℝ :=
  ∑ a, W a * ∏ i, sign (f (shift a (xs i)))

def Equal (f g : BooleanFunction n) (S T : BitString n → ℝ) (m : ℕ) : Prop :=
  ∀ xs : Fin m → BitString n, entry f S xs = entry g T xs

def scoreSum (k : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (f : BooleanFunction n) (W : BitString n → ℝ) : ℝ :=
  ∑ a, W a * (correlation u z f a)^(2*k)

theorem contraction (u : BooleanFunction n) (z : Fin m → BitString n) :
    scoreSum k u z f S = ∑ x : Fin (2*k) → Fin m,
      (∏ i, sign (u (z (x i)))) * entry f S (fun i => z (x i)) := by
  have h (a : BitString n) : (correlation u z f a)^(2*k) =
      ∑ x : Fin (2*k) → Fin m, (∏ i, sign (u (z (x i)))) *
        (∏ i, sign (f (shift a (z (x i))))) := by
    have he := Fintype.prod_sum (fun (_ : Fin (2*k)) (t : Fin m) =>
      sign (u (z t)) * sign (f (shift a (z t))))
    simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,correlation] using he
  simp only [scoreSum,h,entry,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Equal.scoreSum_eq (h : Equal f g S T (2*k)) (u : BooleanFunction n)
    (z : Fin m → BitString n) : scoreSum k u z f S = scoreSum k u z g T := by
  rw [contraction,contraction]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (h _)

theorem self_le (hs : ∀ a, 0 ≤ S a) (f : BooleanFunction n)
    (z : Fin m → BitString n) : S (origin n) * (m:ℝ)^(2*k) ≤ scoreSum k f z f S := by
  rw [← at_origin f z]
  exact single_le_sum (f := fun a => S a * (correlation f z f a)^(2*k))
    (fun a _ => mul_nonneg (hs a) ((even_two_mul k).pow_nonneg _)) (mem_univ (origin n))

theorem contrast (hB : 0 < B) (hk : 0 < k) (ht : ∀ a, 0 ≤ T a)
    (hs : 0 < S (origin n)) (hc : ∑ a, T a ≤ (B:ℝ)^(2*k) * S (origin n))
    {z : Fin m → BitString n} (hz : ∀ a, (B:ℝ)*|correlation f z g a| < m) :
    scoreSum k f z g T < S (origin n) * (m:ℝ)^(2*k) := by
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun a => (correlation f z g a)^(2*k)) univ_nonempty
  have he : (B:ℝ)^(2*k) * (correlation f z g b)^(2*k) < (m:ℝ)^(2*k) := by
    rw [← (even_two_mul k).pow_abs (correlation f z g b),← mul_pow]
    exact pow_lt_pow_left₀ (hz b) (by positivity) (by omega)
  calc
    _ ≤ ∑ a, T a * (correlation f z g b)^(2*k) :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hb a ha) (ht a)
    _ = (∑ a, T a) * (correlation f z g b)^(2*k) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc ((even_two_mul k).pow_nonneg _)
    _ = S (origin n) * ((B:ℝ)^(2*k) * (correlation f z g b)^(2*k)) := by ring
    _ < _ := mul_lt_mul_of_pos_left he hs

theorem Equal.majority (h : Equal f g S T (2*k)) (hB : 0 < B) (hk : 0 < k)
    (hs : ∀ a, 0 ≤ S a) (ht : ∀ a, 0 ≤ T a) (ho : 0 < S (origin n))
    (hc : ∑ a, T a ≤ (B:ℝ)^(2*k) * S (origin n))
    {H : BooleanFunction n → Prop} (hg : H g) :
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f := by
  classical
  have hA (x : BitString n) (c : Candidate H) : |score f x c| ≤ 1 := by
    simp [score,abs_mul,sign_abs]
  rcases Game.alternative hA hB (rows n).le
      (Nat.lt_two_pow_self.le : Fintype.card (Candidate H) ≤ _) with ⟨v,hv⟩|⟨z,hz⟩
  · exact ⟨v,correct v hv⟩
  have hh := contrast hB hk ht ho hc (f := f) (g := g) (z := z) (too_small z hz hg)
  rw [← h.scoreSum_eq] at hh
  exact (hh.not_ge (self_le hs f z)).elim

end Weighted

end QGCT.Masking
