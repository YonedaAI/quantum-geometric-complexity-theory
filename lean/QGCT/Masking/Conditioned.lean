module

public import QGCT.Moments.Classes

/-!
# Moment transfer conditioned on a subset of translations

The rows may come from different subsets of the two translation
groups. Only the target subset must contain the identity translation.
The order threshold depends on the size of the comparison subset,
while the majority and cost bounds continue to use the full input
width. No pointwise matching of the conditioned rows is assumed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open QGCT.Batch (maximumPrice)

namespace Conditioned

variable {n k m B s : ℕ} {f g : BooleanFunction n} {S T : Finset (BitString n)}

def entry (f : BooleanFunction n) (S : Finset (BitString n)) (xs : Fin m → BitString n) : ℝ :=
  ∑ a ∈ S, ∏ i, sign (f (shift a (xs i)))

def Equal (f g : BooleanFunction n) (S T : Finset (BitString n)) (m : ℕ) : Prop :=
  ∀ xs : Fin m → BitString n, entry f S xs = entry g T xs

def scoreSum (k : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (f : BooleanFunction n) (S : Finset (BitString n)) : ℝ :=
  ∑ a ∈ S, (correlation u z f a)^(2*k)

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

theorem Equal.scoreSum_eq (h : Equal f g S T (2*k)) (u : BooleanFunction n)
    (z : Fin m → BitString n) : scoreSum k u z f S = scoreSum k u z g T := by
  rw [contraction,contraction]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (h _)

theorem self_le (hs : (fun _ => false) ∈ S) (f : BooleanFunction n)
    (z : Fin m → BitString n) : (m:ℝ)^(2*k) ≤ scoreSum k f z f S := by
  rw [← at_origin f z]
  exact single_le_sum (f := fun a => (correlation f z f a)^(2*k))
    (fun _ _ => (even_two_mul k).pow_nonneg _) hs

theorem contrast (hB : 0 < B) (hk : 0 < k) (ht : T.Nonempty)
    (hc : T.card ≤ B^(2*k)) {z : Fin m → BitString n}
    (hz : ∀ a ∈ T, (B:ℝ)*|correlation f z g a| < m) :
    scoreSum k f z g T < (m:ℝ)^(2*k) := by
  have he : ∑ a ∈ T, (B:ℝ)^(2*k) * (correlation f z g a)^(2*k) <
      ∑ _a ∈ T, (m:ℝ)^(2*k) := by
    refine sum_lt_sum_of_nonempty ht fun a ha => ?_
    rw [← (even_two_mul k).pow_abs (correlation f z g a),← mul_pow]
    exact pow_lt_pow_left₀ (hz a ha) (by positivity) (by omega)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at he
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (B:ℝ)^(2*k))
  exact he.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

/-- The conditioned information gives an actual majority of translated
and complemented candidates. Any comparison class containing g works. -/
theorem Equal.majority (h : Equal f g S T (2*k)) (hs : (fun _ => false) ∈ S)
    (ht : T.Nonempty) (hB : 0 < B) (hk : 0 < k) (hc : T.card ≤ B^(2*k))
    {H : BooleanFunction n → Prop} (hg : H g) :
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f := by
  classical
  have hA (x : BitString n) (c : Candidate H) : |score f x c| ≤ 1 := by
    simp [score,abs_mul,sign_abs]
  rcases Game.alternative hA hB (rows n).le
      (Nat.lt_two_pow_self.le : Fintype.card (Candidate H) ≤ _) with ⟨v,hv⟩|⟨z,hz⟩
  · exact ⟨v,correct v hv⟩
  have hh := contrast hB hk ht hc (f := f) (g := g) (z := z) (fun a _ => too_small z hz hg a)
  rw [← h.scoreSum_eq] at hh
  exact (hh.not_ge (self_le hs f z)).elim

theorem Equal.size_le (h : Equal f g S T (2*k)) (hs : (fun _ => false) ∈ S)
    (ht : T.Nonempty) (hB : 0 < B) (hk : 0 < k) (hc : T.card ≤ B^(2*k)) :
    size f ≤ reconstruction n B (size g) := by
  obtain ⟨v,rfl⟩ := h.majority hs ht hB hk hc (H := Small (size g)) le_rfl
  exact ensemble_bound v

theorem Equal.price_le (h : Equal f g S T (2*k)) (hs : (fun _ => false) ∈ S)
    (ht : T.Nonempty) (hB : 0 < B) (hk : 0 < k) (hc : T.card ≤ B^(2*k))
    (hg : Cheap s g) : maximumPrice {f} ≤ (reconstruction n B s : ℝ) := by
  obtain ⟨v,rfl⟩ := h.majority hs ht hB hk hc hg
  exact batch_ensemble v

end Conditioned

end QGCT.Masking
