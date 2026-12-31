module

public import QGCT.Gap.MaskHidden

/-!
# Exponential lower bounds on expected adaptive queries

Use arbitrary finite random tapes and any nonnegative real
weights. A single execution on the easy table can only notice
addresses encountered in its own trace, even with unrestricted
interleaving of the invariant profile observations.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {e d : ℕ} {α Ω : Type} [Fintype Ω]

theorem noticed (f : Wire n) (O : Observer (n+e+7*m+(d+1)) d α) :
    #{b : BitString e | O.run (challenge f b m d) ≠ O.run (easy (n+e) m (d+1))} ≤
      (O.trace (easy (n+e) m (d+1))).card := by
  let T := O.trace (easy (n+e) m (d+1))
  apply le_trans _ (card_image_le (s:=T) (f:=address n e m d))
  apply card_le_card
  intro b hb
  by_contra hn
  apply (mem_filter.mp hb).2
  apply O.same (challenge_profile f _ _ _)
  exact fun x hx => outside f (fun he => hn (mem_image.mpr ⟨x,hx,he⟩))

def expected (w : Ω → ℝ) (O : Ω → Observer n d α) (f : Wire n) :=
  ∑ i, w i * (O i |>.trace f).card

theorem randomized (f : Wire n) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (n+e+7*m+(d+1)) d α) {δ : ℝ}
    (sep : ∀ b : BitString e, δ ≤ ∑ i,
      if (O i).run (challenge f b m d) ≠ (O i).run (easy (n+e) m (d+1)) then w i else 0) :
    (2:ℝ)^e * δ ≤ expected w O (easy (n+e) m (d+1)) := by
  have h := sum_le_sum (s:=univ) (fun b _ => sep b)
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (BitString e) = 2^e by simp [BitString],
    sum_comm] at h
  push_cast at h
  apply h.trans
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast noticed f (O i)) (hw i)

def yes (w : Ω → ℝ) (O : Ω → Observer n d Bool) (f : Wire n) :=
  ∑ i, if (O i).run f then w i else 0

theorem randomized_test (f : Wire n) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (n+e+7*m+(d+1)) d Bool) {a b : ℝ}
    (low : yes w O (easy (n+e) m (d+1)) ≤ a)
    (high : ∀ z : BitString e, b ≤ yes w O (challenge f z m d)) :
    (2:ℝ)^e * (b-a) ≤ expected w O (easy (n+e) m (d+1)) := by
  apply randomized f w hw O
  intro z
  apply (sub_le_sub (high z) low).trans
  rw [yes,yes,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  cases (O i).run (challenge f z m d) <;> cases (O i).run (easy (n+e) m (d+1)) <;>
    simp
  linarith [hw i]

theorem randomized_gap_queries (e : ℕ) (hm : 10*d+6 ≤ m)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (1+e+7*m+(d+1)) d Bool)
    (low : ∀ f, saving f ≤ 4*d+1 → yes w O f ≤ 1/3)
    (high : ∀ f, 4*(d:ℝ)+2 ≤ saving f → 2/3 ≤ yes w O f) :
    (2:ℝ)^e / 3 ≤ expected w O (easy (1+e) m (d+1)) := by
  have he : saving (easy (1+e) m (d+1)) ≤ 4*d+1 := by
    have h : (poolCost {easy (1+e) m (d+1)}:ℝ) ≤ 4*d+1 := by
      exact_mod_cast easy_cost (1+e) m d
    exact (sub_le_self _ (maximum_nonnegative _)).trans h
  have h := randomized_test (source (0 : Fin 1)) w hw O (low _ he)
    (fun b => high _ (challenge_saving (primary_varies _) b hm))
  linarith only [h]


theorem randomized_size_queries (hn : 9 ≤ n) (e m d : ℕ)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (n+1+e+7*m+(d+1)) d Bool)
    (low : ∀ f, poolCost {f} ≤ 4*d+1 → yes w O f ≤ 1/3)
    (high : ∀ f, threshold n+11*m+3*(d+1) < poolCost {f} → 2/3 ≤ yes w O f) :
    (2:ℝ)^e / 3 ≤ expected w O (easy (n+1+e) m (d+1)) := by
  have ht : (∅ : Finset (BitString (n+1))).card+2 ≤ 2^n := by
    simp only [card_empty]
    have : n < 2^n := Nat.lt_two_pow_self
    omega
  obtain ⟨f,hf,_⟩ := complete hn _ ht (fun _ => true)
  have h := randomized_test f w hw O (low _ (easy_cost _ _ _)) (fun b => high _ (by
    have := challenge_size hf.active b m d
    have := hf.size
    omega))
  linarith only [h]

theorem randomized_price_queries (hn : 9 ≤ n) (e m d : ℕ)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (n+1+e+7*m+(d+1)) d Bool)
    (low : ∀ f, maximumPrice {f} ≤ 4*d+1 → yes w O f ≤ 1/3)
    (high : ∀ f, (Balance.width (n+1):ℝ) ≤ 4*(maximumPrice {f}+3) → 2/3 ≤ yes w O f) :
    (2:ℝ)^e / 3 ≤ expected w O (easy (n+1+e) m (d+1)) := by
  have ht : (∅ : Finset (BitString (n+1))).card+2 ≤ 2^n := by
    simp only [card_empty]
    have : n < 2^n := Nat.lt_two_pow_self
    omega
  obtain ⟨f,hf,_⟩ := complete hn _ ht (fun _ => true)
  have he : maximumPrice {easy (n+1+e) m (d+1)} ≤ 4*d+1 :=
    (Voting.maximum_cost _).trans (by exact_mod_cast easy_cost (n+1+e) m d)
  have h := randomized_test f w hw O (low _ he) (fun b => high _
    (hf.price.trans (mul_le_mul_of_nonneg_left (challenge_price f b m d) (by norm_num))))
  linarith only [h]

theorem gap_distinct (e : ℕ) (hm : 10*d+6 ≤ m)
    (O : Observer (1+e+7*m+(d+1)) d Bool)
    (low : ∀ f, saving f ≤ 4*d+1 → O.run f = false)
    (high : ∀ f, 4*(d:ℝ)+2 ≤ saving f → O.run f = true) :
    2^e ≤ (O.trace (easy (1+e) m (d+1))).card := by
  have he : saving (easy (1+e) m (d+1)) ≤ 4*d+1 := by
    have h : (poolCost {easy (1+e) m (d+1)}:ℝ) ≤ 4*d+1 := by
      exact_mod_cast easy_cost (1+e) m d
    exact (sub_le_self _ (maximum_nonnegative _)).trans h
  have hh (b : BitString e) : O.run (challenge (source (0 : Fin 1)) b m d) = true :=
    high _ (challenge_saving (primary_varies _) b hm)
  simpa [hh,low _ he,BitString] using noticed (source (0 : Fin 1)) O

end QGCT.Gap.PairTests.Isolation.Xor
