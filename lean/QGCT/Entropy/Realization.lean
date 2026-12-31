module

public import QGCT.Entropy.Obstruction
public import QGCT.LinearRank.Exponential

/-!
# Shannon profiles inside a single sequence of prices

The prices here are chosen before the probability law and accuracy.
They give near-square-root bounds on most truth tables and realize
arbitrary fixed finite profiles for all sufficiently large input sizes.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset Filter
open QGCT.Balance (budget)

namespace QGCT.Entropy

def Large (n : ℕ) (p : SubmodPrice n (budget n)) : Prop :=
  (univ.filter fun f => 4*p.value {f} < Balance.width n * budget n).card ≤
    n + 2^(2^n / 2)

theorem Large.maximal {n L : ℕ} (h : 142 ≤ n) (hl : 4*L ≤ n)
    {p : SubmodPrice n (budget n)} (hp : Large n p) :
    ∃ f : BooleanFunction n, L * (n+1) * budget n < p.value {f} := by
  have hx : 4*(L*(n+1)) < Balance.width n := by
    have hm : L < 2^(n/4) := (show L ≤ n/4 by omega).trans_lt Nat.lt_two_pow_self
    have ha : 4*(L*(n+1)) ≤ 19000000*n*L := by
      rw [show 4*(L*(n+1)) = (4*(n+1))*L by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (ha.trans_lt (Nat.mul_lt_mul_of_pos_left hm (by omega))).trans_le
      (LinearRank.width_exp h)
  unfold Large at hp
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card
    (hp.trans_lt (Balance.exceptional_lt (by omega)))
  have hu : Balance.width n * budget n ≤ 4*p.value {f} :=
    le_of_not_gt (fun u => hf (mem_filter.mpr ⟨mem_univ _,u⟩))
  have ht := (Nat.mul_lt_mul_of_pos_right hx (Balance.budget_pos n)).trans_le hu
  rw [Nat.mul_assoc] at ht
  exact ⟨f, Nat.lt_of_mul_lt_mul_left ht⟩

/-- A simultaneous choice for all n. -/
theorem large_sequence : ∃ p : (n : ℕ) → SubmodPrice n (budget n),
    ∀ n, 10 ≤ n → Large n (p n) := by
  have aux (n : ℕ) : ∃ p : SubmodPrice n (budget n), 10 ≤ n → Large n p := by
    by_cases h : 10 ≤ n
    · obtain ⟨p,hp⟩ := Balance.near_sqrt h
      exact ⟨p,fun _ => hp⟩
    exact ⟨⟨fun _ => 0,fun _ _ _ => le_rfl,rfl,fun _ _ => le_refl 0,
      fun _ _ _ _ => Nat.zero_le _⟩,fun hn => (h hn).elim⟩
  exact Classical.axiomOfChoice aux

variable {Ω I : Type*} {β : I → Type*}
    [Fintype Ω] [Fintype I] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

theorem eventually_simulates (μ : Ω → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (X : (i : I) → Ω → β i) {ε : ℝ} (he : 0 < ε) (D : ℕ) :
    ∀ᶠ n in atTop, ∀ p : SubmodPrice n (budget n), Large n p →
      Simulates p (profile μ X) ε (D*budget n) := by
  obtain ⟨K,hK⟩ := universal μ hm hs X he
  filter_upwards [eventually_ge_atTop 142, eventually_ge_atTop (4*(K*(D+1)))] with n hn hL
  intro p hp
  obtain ⟨f,hf⟩ := hp.maximal hn hL
  exact hK p f (lt_of_eq_of_lt (by ring) hf)

/-- The same large price violates every fixed inequality falsified by
a Shannon profile, by arbitrarily many gate units. -/
theorem eventually_violate (μ : Ω → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (X : (i : I) → Ω → β i) (c : Set I → ℝ) (hh : 0 < score c (profile μ X)) (D : ℕ) :
    ∀ᶠ n in atTop, ∀ p : SubmodPrice n (budget n), Large n p →
      ∃ (T : Pool n) (A : I → Pool n), (D : ℝ)*budget n < score c (costs p T A) := by
  obtain ⟨K,hK⟩ := obstruction μ hm hs X c hh
  filter_upwards [eventually_ge_atTop 142, eventually_ge_atTop (4*(K*(D+1)))] with n hn hL
  intro p hp
  obtain ⟨f,hf⟩ := hp.maximal hn hL
  by_contra! h
  have hg := hK (D := D*budget n) p (fun T A => by rw [Nat.cast_mul]; exact h T A) f
  exact hf.not_ge (hg.trans_eq (by ring))

end QGCT.Entropy
