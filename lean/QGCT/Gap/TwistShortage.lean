module

public import QGCT.Gap.TwistRandom

/-!
# A three-term rounding deficit costs at most 8/27 on average

If one helper is missing, failure means all three bits are
zero. If two are missing, linearity leaves the event that all
three bits are one. Both estimates are sharp for those trials.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.RandomRound

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type} [Fintype α] [DecidableEq α]

theorem product (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  have h₁ := mul_nonneg (sq_nonneg (a-b)) hc
  have h₂ := mul_nonneg (sq_nonneg (a+b-2*c))
    (show 0 ≤ 4*a+4*b+c by positivity)
  nlinarith

theorem miss_one (a b c : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : 1 ≤ a+b+c) : (1-a)*(1-b)*(1-c) ≤ 8/27 := by
  have ht := product _ _ _ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
  have hs : (1-a+(1-b)+(1-c))^3 ≤ (2:ℝ)^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith

theorem miss_two (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 2 ≤ a+b+c) (hu : a+b+c ≤ 3) : 2-(a+b+c)+a*b*c ≤ 8/27 := by
  have ht := product a b c ha hb hc
  let s := a+b+c
  have h₁ : 0 ≤ s-2 := by unfold s; linarith
  have h₂ : 0 ≤ 23-s^2-2*s := by
    have : 2 ≤ s := h
    have : s ≤ 3 := hu
    nlinarith
  have hp : 0 ≤ (a+b+c-2)*(23-(a+b+c)^2-2*(a+b+c)) := mul_nonneg h₁ h₂
  nlinarith

namespace Trial

variable (t : Trial α) {s : Finset α}

omit [Fintype α] in
theorem one_formula (hs : s.card = 3) (x : α → Bool) :
    ((1 - ∑ i ∈ s, coin x i : ℕ) : ℝ) =
      ∏ i ∈ s, if x i = false then 1 else 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  simp [hab,hac,hbc]
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    norm_num [coin,ha,hb,hc]

omit [Fintype α] in
theorem two_formula (hs : s.card = 3) (x : α → Bool) :
    ((2 - ∑ i ∈ s, coin x i : ℕ) : ℝ) =
      2 - (∑ i ∈ s, (coin x i : ℝ)) + ∏ i ∈ s, if x i = true then 1 else 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  simp [hab,hac,hbc]
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    norm_num [coin,ha,hb,hc]

theorem expected_one (hs : s.card = 3) (h : 1 ≤ ∑ i ∈ s, t.p i) :
    t.mean (fun x => ((1 - ∑ i ∈ s, coin x i : ℕ) : ℝ)) ≤ 8/27 := by
  simp only [one_formula hs,event]
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  simp [hab,hac,hbc,rate,← add_assoc,← mul_assoc] at h ⊢
  exact miss_one _ _ _ (t.le _) (t.le _) (t.le _) h

theorem expected_two (hs : s.card = 3) (h : 2 ≤ ∑ i ∈ s, t.p i) :
    t.mean (fun x => ((2 - ∑ i ∈ s, coin x i : ℕ) : ℝ)) ≤ 8/27 := by
  simp only [two_formula hs,t.add,t.sub,t.const,t.event,t.interchange,t.average_coin]
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  simp [hab,hac,hbc,rate,← add_assoc,← mul_assoc] at h ⊢
  exact miss_two _ _ _ (t.pos _) (t.pos _) (t.pos _) h
    (by linarith [t.le a,t.le b,t.le c])

theorem expected (hs : s.card = 3) (j : ℕ) (hj : j < 3) (h : (j:ℝ) ≤ ∑ i ∈ s, t.p i) :
    t.mean (fun x => ((j - ∑ i ∈ s, coin x i : ℕ) : ℝ)) ≤ 8/27 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · norm_num
  · exact t.expected_one hs (by simpa using h)
  exact t.expected_two hs (by simpa using h)

end Trial

end QGCT.Gap.Cover.RandomRound
