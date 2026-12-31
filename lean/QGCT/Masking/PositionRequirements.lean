module

public import QGCT.Masking.PositionScale
public import QGCT.Masking.PositionFinite

/-!
# Two necessary conditions for universal position families

If the cap on any one pool is too small, even listing all pools
cannot recover polynomial size. Independently, for a fixed bound on
the number of pools, sparse addresses can defeat every member at
once. These obstructions allow arbitrary, nonmonotone size bounds.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Positions

variable {n k : ℕ} {f g : BooleanFunction n} {F : Family n}

theorem matches_of_sample (h : SampleAgreement f g k)
    (hw : ∀ U ∈ F, U.card ≤ k) : Matches F f g := by
  intro U hu
  obtain ⟨e,hi,he⟩ := h U.card (hw U hu) (fun i => (U.equivFin.symm i).val)
  refine ⟨e,hi,fun a x hx => ?_⟩
  simpa using he a (U.equivFin ⟨x,hx⟩)

variable {a h d : ℕ → ℕ} {P : Pools}

def Within (a h : ℕ → ℕ) (P : Pools) : Prop :=
  (∃ A : ℕ, ∀ᶠ n in atTop, (P n).card ≤ 2^(A*(a n+n))) ∧
    ∀ᶠ n in atTop, ∀ U ∈ P n, U.card ≤ 2^(n-h n)

def Required (a h : ℕ → ℕ) : Prop :=
  Scale (fun n => 2^(n-h n)) ∧
    ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * (a n + n) * digits n

theorem order_scale (hp : PreservesSize P ∨ PreservesPrice P)
    (hd : ∀ᶠ n in atTop, ∀ U ∈ P n, U.card ≤ d n) : Scale d := by
  let r (n : ℕ) := (P n).sup Finset.card
  obtain ⟨f,g,ha,he,hs,hc⟩ := exists_scale_test r
  have hm (n : ℕ) : Matches (P n) (f n) (g n) :=
    matches_of_sample (ha n) fun _ hu => le_sup (f := Finset.card) hu
  have hg : PolynomiallyBounded (fun n => size (g n)) := easyBudget_poly.mono_of_le he
  have hr : Scale r := by
    rcases hp with h|h
    · exact hs.mp (h _ _ hm hg)
    exact hc.mp (h _ _ hm (batch_poly_of_size hg))
  apply PolynomiallyBounded.mono hr
  filter_upwards [hd] with n hn
  have he : r n ≤ d n := Finset.sup_le hn
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_left (Nat.add_le_add_right he _) (Nat.succ_pos _))

theorem Required.of_preservation (hw : Within a h P)
    (hp : PreservesSize P ∨ PreservesPrice P) : Required a h := by
  obtain ⟨⟨A,hA⟩,hw⟩ := hw
  have hs := order_scale hp hw
  obtain ⟨e,he⟩ := hs.resolves
  obtain ⟨B,hB⟩ := necessary_scale hp
  refine ⟨hs,(4*A+6)*B,?_⟩
  filter_upwards [hA,hw,he,hB,eventually_ge_atTop 1] with n ha hn hr hb h1
  have hh : h n ≤ n := by
    by_contra! hx
    have hpow : 1 < 2^(n+1) := Nat.one_lt_two_pow (by omega)
    simp [Resolves,Nat.sub_eq_zero_of_le hx.le] at hr
  have hd : h n ≤ deficit (P n) := by
    have hl : Nat.clog 2 ((P n).sup Finset.card) ≤ n-h n :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Finset.sup_le hn)
    unfold deficit
    omega
  have ha' : familyBits (P n) ≤ A*(a n+n) := (Nat.clog_le_iff_le_pow (by decide)).mpr ha
  calc
    _ ≤ _ := (Nat.pow_le_pow_left hd 2).trans hb
    _ ≤ (4*(A*(a n+n))+6*(a n+n)) * ((Nat.log 2 n+1)*B) := by gcongr;omega
    _ = _ := by unfold digits; ring

end Positions

end QGCT.Masking
