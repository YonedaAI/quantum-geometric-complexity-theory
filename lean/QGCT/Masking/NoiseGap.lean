module

public import QGCT.Masking.NoisePadding

/-!
# A simultaneous noise bound at every order for hard and easy tables

Each width admits the same pair for all orders. The easy predicate
has quadratic gate count. The other predicate is chosen by counting,
so its large price and size give no explicit family of lower bounds.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Filter

namespace Noise

variable {m n : ℕ}

def QuadraticError (f g : BooleanFunction n) : Prop :=
  ∀ d, TVClose f g d ((2*(d:ℝ)*↑(d-1 : ℕ))/2^n)

theorem QuadraticError.entries {f g : BooleanFunction n} (h : QuadraticError f g) (d : ℕ) :
    EntryClose f g d ((4*(d:ℝ)*↑(d-1 : ℕ))/2^n) := by
  convert (h d).entries using 1
  ring

theorem many_padded (hm : 0 < m) (hfit : m+m+1 ≤ n) :
    ∃ g : BooleanFunction n, size g ≤ graphCost m + 2*(n-(m+m+1)) + 2 ∧
      2^(2^m) ≤ {f : BooleanFunction n | QuadraticError f g}.ncard := by
  have hh : ∃ p, n = m+m+p+1 := ⟨n-(m+m+1),by omega⟩
  obtain ⟨p,rfl⟩ := hh
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b,hb⟩ := exists_power_word m
  let G := fun h => extendTag p (marked b h)
  refine ⟨G (fun _ => false),?_,?_⟩
  · apply (extendTag_cost _ _).trans
    have hc := marked_cost b hb
    omega
  have hi : Function.Injective G :=
    (extendTag_injective (m+m) p).comp (marked_injective b)
  have hc : (Set.range G).ncard = 2^(2^m) := by
    rw [Set.ncard_range_of_injective hi]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨h,rfl⟩ d
  simp only [G,marked,extendTag_eq]
  exact ((graph_thin b).fixed p).tv _ _ d

theorem high_price (hm : 0 < m) (hfit : m+m+1 ≤ n) :
    ∃ f g : BooleanFunction n, QuadraticError f g ∧
      size g ≤ graphCost m + 2*(n-(m+m+1)) + 2 ∧
      ∀ s : ℕ, classExponent n s < 2^m → (s:ℝ) < maximumPrice {f} := by
  obtain ⟨g,hg,hc⟩ := many_padded hm hfit
  let S := {f : BooleanFunction n | QuadraticError f g}
  have hs : S.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp
    ((by positivity : 0 < 2^(2^m)).trans_le hc)
  obtain ⟨f,hf,hmax⟩ := Set.exists_max_image S (fun f => maximumPrice {f}) (Set.toFinite _) hs
  refine ⟨f,g,hf,hg,fun s he => ?_⟩
  by_contra! hn
  let T := {u : BooleanFunction n | maximumPrice {u} ≤ (s:ℝ)}
  have hst : S ⊆ T := fun u hu => (hmax u hu).trans hn
  have ht : T.ncard ≤ 2 ^ classExponent n s := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card n s
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) he).not_ge
    (hc.trans ((Set.ncard_mono hst).trans ht))

theorem gap_width (n : ℕ) :
    ∃ f g : BooleanFunction n, QuadraticError f g ∧ size g ≤ 10*n^2+10 ∧
      ∀ s : ℕ, classExponent n s < 2^((n-1)/2) → (s:ℝ) < maximumPrice {f} := by
  by_cases hn : 3 ≤ n
  · obtain ⟨f,g,he,hg,hp⟩ := high_price (m := (n-1)/2) (n := n) (by omega) (by omega)
    refine ⟨f,g,he,hg.trans ?_,hp⟩
    unfold graphCost
    have hm : 2*((n-1)/2)+1 ≤ n := by omega
    have hd : n-((n-1)/2+(n-1)/2+1) ≤ 1 := by omega
    have hq (x y z : ℕ) (hx : 2*x+1 ≤ y) (hz : z ≤ 1) :
        30*x^2+12*x+2 + 2*z + 2 ≤ 10*y^2+10 := by
      nlinarith only [Nat.pow_le_pow_left hx 2,hz,Nat.zero_le x,Nat.zero_le (x^2)]
    exact hq _ _ _ hm hd
  let g : BooleanFunction n := fun _ => false
  have hg : size g ≤ 1 :=
    (Circuits.Synthesis.const (s := Circuits.inputs n) false).complexity_le
  refine ⟨g,g,fun d S _ => ?_,by omega,fun s hs => ?_⟩
  · simp [tv,variation,mass,Positions.Stencil.gap]
    positivity
  simp [show (n-1)/2 = 0 by omega,classExponent] at hs

theorem growth (e : ℕ) : ∀ᶠ n in atTop, n^e < 2^((n-1)/2) := by
  filter_upwards [power_domination (2*e+1),eventually_ge_atTop 4] with n hn hn'
  by_contra! h
  have hl : 2^n ≤ (2^((n-1)/2))^2 * 4 := by
    rw [← pow_mul,show (4:ℕ) = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,Nat.mul_comm 2 e,pow_mul] at hn
  exact hn.not_ge (hl.trans (Nat.mul_le_mul (Nat.pow_le_pow_left h _) hn'))

theorem gap :
    ∃ f g : Tables, (∀ n, QuadraticError (f n) (g n)) ∧ (∀ n, size (g n) ≤ 10*n^2+10) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ n in atTop,
        (s n:ℝ) < maximumPrice {f n} ∧ s n < size (f n) := by
  choose f g he hg hp using gap_width
  refine ⟨f,g,he,hg,fun s hs => ?_⟩
  obtain ⟨e,hh⟩ := classExponent_poly hs
  filter_upwards [hh,growth e] with n hn hl
  have hu := hp n (s n) (hn.trans_lt hl)
  exact ⟨hu,Nat.cast_lt (α := ℝ) |>.mp (hu.trans_le (maximum_complexity _))⟩

end Noise

end QGCT.Masking
