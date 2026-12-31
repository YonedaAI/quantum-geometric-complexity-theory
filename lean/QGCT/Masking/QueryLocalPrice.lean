module

public import QGCT.Masking.QueryLocalPositive

/-!
# From a return degree to raw local network prices

Positive cost is equivalent to odd return whenever the input width
and the query count are positive. The sharper relative price curve
and the atom lower bound apply in the indicated budget interval.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField QGCT.TensorPricing QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.PlaceGram

open Witness Leading

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K)
    {n q u B : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {R : BooleanFunction n → ι → BooleanFunction n}
    {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem positive_iff (hn : 0 < n) (hq : 0 < q) (u : ℕ) (ha : Available R)
    (hab : 0 < dist a b) :
    let M := Witness.gram (raw h s P R q) (Table.circuits n u)
    (0 < sInf (networkPrices a b M) ↔ Odd (degree P / Nat.gcd H.index (degree P))) ∧
    (0 < sInf (binaryNetworkPrices a b M) ↔ Odd (degree P / Nat.gcd H.index (degree P))) := by
  dsimp only
  rcases Nat.even_or_odd (degree P / Nat.gcd H.index (degree P)) with he|ho
  · have hc := even_collapse h s P R he (Table.nonempty_classes (s := u) (.inl hn)).1 q
    obtain ⟨hh,hb⟩ := hc.free a b
    simp [hh,hb,Nat.not_odd_iff_even.mpr he]
  have ht := positive hn hq (Nat.gcd_pos_of_pos_right _ (degree_pos P)) u ha (odd_return h s P R ho q)
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_binaryNetworkPrice ..).csInf_eq,twoSitePrice]
  exact ⟨iff_of_true (mul_pos hab (bits_pos ht)) ho,
    iff_of_true (mul_pos hab (Nat.cast_pos.mpr (Nat.clog_pos (by decide) ht))) ho⟩

theorem prices (hB : 0 < B) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ u, n^j ≤ u → u*n^j ≤ 2^n →
    ∀ {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
      {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
      [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
      (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K),
      Nat.gcd H.index (degree P)*(n+1) ≤ u →
      Odd (degree P / Nat.gcd H.index (degree P)) → ∀ q,
      Profile B u (raw h s P (@translates n) q) ∧ Profile B u (raw h s P (@padded n) q) := by
  obtain ⟨j,hj,hr⟩ := profiles hB
  refine ⟨j,hj,?_⟩
  intro n hn u hu hv K _ _ p _ _ m _ H _ _ h s P hc ho q
  have hg := Nat.gcd_pos_of_pos_right H.index (degree_pos P)
  have hh : Fintype.card (BitString n) + 1 ≤ 2^(n+1) := by
    rw [Moments.rows,pow_succ]
    have : 0 < 2^n := by positivity
    omega
  exact ⟨hr _ hn _ hu hv (ordinary_available n) (odd_return h s P _ ho q)
    ((Nat.le_succ _).trans hh) hg hc,
    hr _ hn _ hu hv (padded_available n) (odd_return h s P _ ho q)
      (by rw [Fintype.card_option]; exact hh) hg hc⟩

end Coherent.PlaceGram

end QGCT.Masking
