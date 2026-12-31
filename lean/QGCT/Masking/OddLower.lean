module

public import QGCT.Masking.OddCounting

/-!
# Two lower bounds for the largest even-moment class

A point indicator and its signed translates give the linear exponent.
Odd powers give the exponential exponent. Both constructions are valid
at every positive even order, including order two.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {n k : ℕ}

def signedPoint (u : BitString n × Bool) (x : BitString n) : Bool := decide (x = u.1) ^^ u.2

theorem signedPoint_injective (hn : 2 ≤ n) : Function.Injective (signedPoint (n := n)) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ h
  have hcard : ({v,w} : Finset (BitString n)).card < (univ : Finset (BitString n)).card := by
    have hi := card_insert_le v {w}
    have hp : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    simp only [card_singleton] at hi
    simp only [card_univ, BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact hi.trans_lt ((by decide : 1+1 < 2^2).trans_le hp)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert,mem_singleton,not_or] at hx
  have hab : a = b := by simpa [signedPoint,hx.1,hx.2] using congrFun h x
  subst b
  have hvw : v = w := by
    have he : (decide (v = v) ^^ a) = (decide (v = w) ^^ a) := congrFun h v
    simpa using Bool.xor_left_inj.mp he
  rw [hvw]

def originPoint (n : ℕ) (x : BitString n) : Bool := decide (x = fun _ => false)

theorem signedPoint_match (u : BitString n × Bool) (k : ℕ) :
    EvenAgreement (signedPoint u) (originPoint n) k := by
  have he : signedPoint u = fun x => (originPoint n ∘ shift u.1) x ^^ u.2 := by
    funext x
    simp [signedPoint,originPoint,funext_iff,shift]
  intro xs
  rw [he,moment_complement_even,moment_translate]

theorem many_signed_points (hn : 2 ≤ n) (k : ℕ) :
    2^(n+1) ≤ {f : BooleanFunction n | EvenAgreement f (originPoint n) k}.ncard := by
  have hc : (Set.range (signedPoint (n := n))).ncard = 2^(n+1) := by
    rw [Set.ncard_range_of_injective (signedPoint_injective hn), Nat.card_prod, pow_succ]
    simp [BitString,Nat.card_eq_fintype_card]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨u,rfl⟩
  exact signedPoint_match u k

/-- A class of at least `2^max(n+1, 2^m+m)` elements, at
`m = floor(n/(k+1))`. -/
theorem large_even_class (hn : 2 ≤ n) (hk : 0 < k) :
    ∃ g : BooleanFunction n, 2^max (n+1) (2^(n/(k+1)) + n/(k+1)) ≤
      {f : BooleanFunction n | EvenAgreement f g k}.ncard := by
  by_cases h : 2^(n/(k+1)) + n/(k+1) ≤ n+1
  · rw [max_eq_left h]
    exact ⟨_,many_signed_points hn k⟩
  rw [max_eq_right (le_of_not_ge h)]
  have hm : 0 < n/(k+1) := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at h
    simp at h
  have hfit : k * (n/(k+1)) + n/(k+1) ≤ n := by
    simpa [Nat.add_mul] using Nat.mul_div_le n (k+1)
  obtain ⟨g,_,_,_,hc⟩ := odd_matching_families hm hk hfit
  exact ⟨g,hc⟩

end QGCT.Masking
