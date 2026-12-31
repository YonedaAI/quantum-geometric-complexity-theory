module

public import QGCT.Gap.ZoneMoves

/-!
# Local prices extend across any globally priced boundary

A feasible potential q charges at least r for every excluded state.
Multiply the normalized local potential by a, add q and cap at r.
On a gate or exchange leaving the family, q alone covers the cap.
The normalized result is globally feasible.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

structure Wall (D : Set (Pool n)) (q : Pool n → ℚ) (r : ℚ) : Prop extends Down D where
  legal : Admissible q
  zero : q ∅ = 0
  positive : 0 < r
  outside : ∀ S ∉ D, r ≤ q S

def mix (D : Set (Pool n)) (q p : Pool n → ℚ) (r a : ℚ) (S : Pool n) :=
  if S ∈ D then min r (q S + a * (p S-p ∅)) else r

theorem mix_le : mix D q p r a S ≤ r := by
  unfold mix
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem mix_in (hs : S ∈ D) : mix D q p r a S = min r (q S + a*(p S-p ∅)) :=
  ite_eq_left hs

theorem mix_out (hs : S ∉ D) : mix D q p r a S = r := ite_eq_right hs

theorem mix_upper (hs : S ∈ D) : mix D q p r a S ≤ q S + a*(p S-p ∅) := by
  rw [mix_in hs]
  exact min_le_right _ _

namespace Wall

variable (h : Wall D q r) (ha : 0 ≤ a) (hp : Feasible (moves D) p)

include h

theorem below (hs : q S < r) : S ∈ D := by_contra fun he => hs.not_ge (h.outside S he)

theorem empty_value : mix D q p r a ∅ = 0 := by
  rw [mix_in h.empty,h.zero,sub_self,mul_zero,add_zero,min_eq_right h.positive.le]

include ha hp

theorem mono : Monotone (mix D q p r a) := by
  intro S T he
  by_cases ht : T ∈ D
  · rw [mix_in (h.lower ht he),mix_in ht]
    exact min_le_min le_rfl (add_le_add (h.legal.mono he)
      (mul_le_mul_of_nonneg_left (sub_le_sub (h.toDown.mono hp ht he) le_rfl) ha))
  rw [mix_out ht]
  exact mix_le

theorem free : mix D q p r a (inputs n) ≤ mix D q p r a ∅ := by
  rw [mix_in h.initial,mix_in h.empty]
  exact min_le_min le_rfl (add_le_add h.legal.free
    (mul_le_mul_of_nonneg_left (sub_le_sub (h.toDown.free hp) le_rfl) ha))

theorem square (S T : Pool n) : mix D q p r a (S ∪ T) + mix D q p r a (S ∩ T) ≤
    mix D q p r a S + mix D q p r a T := by
  have ml := h.mono ha hp (Set.inter_subset_left : S ∩ T ⊆ S)
  have mr := h.mono ha hp (Set.inter_subset_right : S ∩ T ⊆ T)
  have mu : mix D q p r a (S ∪ T) ≤ r := mix_le
  by_cases hs : S ∈ D
  · by_cases ht : T ∈ D
    · have mi := mix_upper (q:=q) (r:=r) (a:=a) (p:=p) (h.lower hs
        (Set.inter_subset_left : S ∩ T ⊆ S))
      simp only [mix_in hs,mix_in ht] at ml mr ⊢
      by_cases es : r ≤ q S + a*(p S-p ∅)
      · rw [min_eq_left es]
        exact add_le_add mu mr
      by_cases et : r ≤ q T + a*(p T-p ∅)
      · rw [min_eq_left et,add_comm _ r]
        exact add_le_add mu ml
      rw [min_eq_right (le_of_not_ge es),min_eq_right (le_of_not_ge et)]
      by_cases hu : S ∪ T ∈ D
      · have mp := mul_le_mul_of_nonneg_left (h.toDown.square hp hu) ha
        have mq := h.legal.square S T
        exact (add_le_add (mix_upper hu) mi).trans (by linarith only [mp,mq])
      have mp := mul_le_mul_of_nonneg_left (h.toDown.mono hp hs
        (Set.inter_subset_left : S ∩ T ⊆ S)) ha
      have mn := mul_le_mul_of_nonneg_left (h.toDown.mono hp ht (Set.empty_subset _)) ha
      exact (add_le_add mu mi).trans (by linarith only [mp,mn,h.legal.square S T,h.outside _ hu])
    rw [mix_out ht,add_comm _ r]
    exact add_le_add mu ml
  rw [mix_out hs]
  exact add_le_add mu mr

theorem step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) :
    mix D q p r a (insert (applyGate o v) S) ≤ mix D q p r a S + (a+1) := by
  have mu : mix D q p r a (insert (applyGate o v) S) ≤ r := mix_le
  by_cases hs : S ∈ D
  · rw [mix_in hs]
    by_cases es : r ≤ q S + a*(p S-p ∅)
    · rw [min_eq_left es]
      linarith only [ha,mu]
    rw [min_eq_right (le_of_not_ge es)]
    by_cases hu : insert (applyGate o v) S ∈ D
    · have mp := mul_le_mul_of_nonneg_left (h.toDown.step hp o v hv hu) ha
      exact (mix_upper hu).trans (by linarith only [mp,h.legal.step S o v hv])
    have mn := mul_le_mul_of_nonneg_left (h.toDown.mono hp hs (Set.empty_subset _)) ha
    linarith only [mu,ha,mn,h.legal.step S o v hv,h.outside _ hu]
  rw [mix_out hs]
  linarith only [ha,mu]

theorem extend : Feasible (rules n) (fun S => mix D q p r a S / (a+1)) := by
  have hl : 0 < a+1 := by linarith
  apply (feasible_iff _).mpr
  refine ⟨div_le_div_of_nonneg_right (h.free ha hp) hl.le,?_,?_,?_⟩
  · intro S T he
    exact div_le_div_of_nonneg_right (h.mono ha hp he) hl.le
  · intro S T
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (h.square ha hp S T) hl.le
  intro S o v hv
  simpa only [add_div,div_self hl.ne'] using
    div_le_div_of_nonneg_right (h.step ha hp S o v hv) hl.le

end Wall

end QGCT.Gap.Library.Zone
