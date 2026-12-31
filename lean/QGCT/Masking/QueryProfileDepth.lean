module

public import QGCT.Masking.QueryProfileExponential

/-!
# A sharp criterion for an exponential separation on a subsequence

A robust exponential separation occurs infinitely often exactly when
usable even orders fail to diverge. It occurs at every large width
exactly when the usable orders are eventually bounded.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

theorem Transfer.deep (h : Transfer α U M) (r : ℕ) (hB : PolynomiallyBounded B)
    (hp : 0 < p) :
    ∃ j : ℕ, ∀ᶠ n in atTop,
      Gap M n (width α n) r (B n) (fraction p n) (fraction p n) →
      Magnitude.depth U n ≤ j := by
  obtain ⟨P,hP,hh⟩ := h.cap r
  obtain ⟨d,hd⟩ := hP
  obtain ⟨k,hk⟩ := eventually_atTop.mp hd
  let j := (d+1)*p
  have hj : 0 < j := by unfold j; positivity
  refine ⟨j,?_⟩
  filter_upwards [hh,fraction_base hj,fraction_dominates hj hB,
    eventually_ge_atTop k] with n hn hu hb ht
  intro hg
  by_contra! he
  have hl : load U n ≤ fraction j n :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega) hj)
  have hc := hg.bound hb (hn _ hu hl)
  apply hc.not_ge
  apply (hk _ (ht.trans hu)).trans
  dsimp only [fraction]
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2),Nat.le_div_iff_mul_le hp,mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ d))).trans
    (Nat.div_mul_le_self n j)

def Exponential (α : ℝ) (r : ℕ) (M : Magnitude.Tests) :=
  ∃ B, PolynomiallyBounded B ∧ ∃ p : ℕ, 0 < p ∧ ∃ᶠ n in atTop,
    Gap M n (width α n) r (B n) (fraction p n) (fraction p n)

def Everywhere (α : ℝ) (r : ℕ) (M : Magnitude.Tests) :=
  ∃ B, PolynomiallyBounded B ∧ ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop,
    Gap M n (width α n) r (B n) (fraction p n) (fraction p n)

theorem Profile.exponential (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1) (r : ℕ) :
    Exponential α r M ↔ ∃ j, ∃ᶠ n in atTop, Magnitude.depth U n ≤ j := by
  constructor
  · rintro ⟨B,hB,p,hp,hh⟩
    obtain ⟨j,hj⟩ := h.transfer.deep r hB hp
    exact ⟨j,(hh.and_eventually hj).mono fun _ hn => hn.2 hn.1⟩
  rintro ⟨j,hj⟩
  obtain ⟨B,hB,p,hp,ht⟩ := h.lower.shallow_gaps ha hl r j
  exact ⟨B,hB,p,hp,(hj.and_eventually ht).mono fun _ hn => hn.2 hn.1⟩

theorem Profile.everywhere (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1) (r : ℕ) :
    Everywhere α r M ↔ ∃ j, ∀ᶠ n in atTop, Magnitude.depth U n ≤ j := by
  constructor
  · rintro ⟨B,hB,p,hp,hh⟩
    obtain ⟨j,hj⟩ := h.transfer.deep r hB hp
    exact ⟨j,(hh.and hj).mono fun _ hn => hn.2 hn.1⟩
  rintro ⟨j,hj⟩
  obtain ⟨B,hB,p,hp,ht⟩ := h.lower.shallow_gaps ha hl r j
  exact ⟨B,hB,p,hp,(hj.and ht).mono fun _ hn => hn.2 hn.1⟩

theorem Profile.empty (h : Profile α (fun _ => ∅) M) (ha : 0 < α) (hl : α ≤ 1) (r : ℕ) :
    Everywhere α r M := by
  apply (h.everywhere ha hl r).mpr
  refine ⟨0,Eventually.of_forall fun n => ?_⟩
  by_contra! hh
  obtain ⟨_,_,hx⟩ := Magnitude.attained hh
  exact hx.elim

end Coherent.Quotients.Fusion

end QGCT.Masking
