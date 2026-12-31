module

public import QGCT.Masking.QueryQuotientAbundance

/-!
# Exponentially robust circuit and submodular gaps below either noise threshold

At each sufficiently large width a single reference on the smaller
quotient agrees with doubly exponentially many robustly hard tables
through every requested order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

variable {α a b v' : ℝ} {D : ℕ → ℕ}

theorem abundant (ha : 0 < α) (hl : α ≤ 1) (hc : 0 < c) (hb : 0 < b)
    (he : b < 2 ∨ b^2 < rate α c) (hd : PolynomiallyBounded D) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ Abundant α D c a b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rcases he with he|he
  · obtain ⟨a,hp,ht⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2)
      ((one_lt_div hb).mpr he))
    obtain ⟨hr,ht⟩ := lt_min_iff.mp ht
    exact ⟨a,hp,hr,abundant_ambient hl hp hr hb ((lt_div_iff₀ hb).mp ht) hd _⟩
  have hm := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) ha
  have hs := (one_lt_div (by positivity : 0 < b^2)).mpr he
  have ht : (1:ℝ) < Real.sqrt (min (2^α) (rate α (c+1)/b^2)) :=
    (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact lt_min hm hs)
  obtain ⟨a,hp,hr⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2) ht)
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hr
  obtain ⟨hw,hx⟩ := lt_min_iff.mp ((Real.lt_sqrt (by positivity)).mp hv)
  exact ⟨a,hp,hu,abundant_quotient ha hl hp hb hw ((lt_div_iff₀ (by positivity)).mp hx) hd⟩

def robust (g : BooleanFunction n) (d c : ℕ) (ε v : ℝ) :=
  {f ∈ around g d c ε | Dense.Strong f v}

theorem Large.many (h : Large n m d c t r ε) (hr : 0 < r)
    (hw : (Dense.weak n v').ncard ≤ 2^(r/2)) :
    ∃ g : BooleanFunction n, Tree m 0 g ∧ size g ≤ t ∧
      2^(r-1) ≤ (robust g d c ε v').ncard := by
  obtain ⟨g,hg,hc,hs⟩ := h
  refine ⟨g,hg,hc,?_⟩
  have hu : around g d c ε ⊆ robust g d c ε v' ∪ Dense.weak n v' := by
    intro f hf
    by_cases h : Dense.Strong f v'
    · exact Or.inl ⟨hf,h⟩
    exact Or.inr h
  have hh := ((hs.trans (Set.ncard_mono hu)).trans (Set.ncard_union_le ..)).trans
    (Nat.add_le_add_left (hw.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : r/2 ≤ r-1))) _)
  rw [show 2^r = 2^(r-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hr]] at hh
  omega

theorem Abundant.robust (h : Abundant α D c a b) (ha : 1 < a) (hl : a < 2)
    (hp : 1 < v') (hv : v'^2 < a) :
    ∃ S, PolynomiallyBounded S ∧ ∀ᶠ n in atTop, ∃ g : BooleanFunction n,
      Tree (width α n) 0 g ∧ size g ≤ S n ∧
        2^(⌊a^n⌋₊-1) ≤ (Quotients.robust g (D n) c (1/b^n) v').ncard := by
  obtain ⟨S,hS,hg⟩ := h
  refine ⟨S,hS,?_⟩
  filter_upwards [hg,Dense.rare hp hv hl (by decide : 0 < 2)] with n hn hh
  exact hn.many (Nat.le_floor (by simpa using one_le_pow₀ ha.le (n := n))) hh

end Coherent.Quotients

end QGCT.Masking
