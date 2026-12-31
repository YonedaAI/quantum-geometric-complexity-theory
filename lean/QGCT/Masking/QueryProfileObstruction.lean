module

public import QGCT.Masking.QueryProfileRobust

/-!
# Robust failure at every deficient budget

For each permitted budget, infinitely many widths admit a single
pairwise compatible family with a polynomial-size member and at least
2^budget members whose translates and complements stay expensive even
after the same number of table edits.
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

def Obstruction (α : ℝ) (r : ℕ) (A : ℕ → ℕ) (M : Magnitude.Tests) :=
  ∃ B, PolynomiallyBounded B ∧ ∀ F, Fits A F →
    ∃ᶠ n in atTop, Gap M n (width α n) r (B n) (F n) (F n)

theorem Base.radius (ha : Base A) (hf : Fits A F) : Fits A (fun n => radiusCost n (F n)) := by
  have hn : Fits A id := ha.poly (by fun_prop)
  apply (ha.apply (ha.sum hn hf)
    (show PolynomiallyBounded (fun n => radiusCost n n) by dsimp only [radiusCost,overhead]; fun_prop)).weaken
  filter_upwards with n
  dsimp only [id_eq,radiusCost,overhead]
  gcongr <;> omega

theorem Gap.mono (h : Gap M n m r s x l) (he : y ≤ l) : Gap M n m r s x y := by
  obtain ⟨X,g,hg,hc,ht,hm,hh⟩ := h
  exact ⟨X,g,hg,hc,ht,hm,(Nat.pow_le_pow_right (by decide : 0<2) he).trans hh⟩

theorem Gap.bound (h : Gap M n m r s x l) (hs : s ≤ u)
    (ht : ∀ f g, Tree m r g → M n f g → PairBound f g u y) : x < y := by
  obtain ⟨X,g,hg,hc,ht',hm,hh⟩ := h
  obtain ⟨f,hf,hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp ((by positivity : 0<2^l).trans_le hh)
  exact (hard_self hb).1.trans_le ((ht f g ht' (hm f hf g hg)).1 (hc.trans hs))

theorem Mass.obstruction (h : Mass α M D) (ha : Base A)
    (hd : ¬ Fits A D) (r : ℕ) : Obstruction α r A M := by
  obtain ⟨B,hB,hb⟩ := h.gaps r
  refine ⟨B,hB,?_⟩
  intro F hf
  by_contra! hh
  apply hd
  apply (ha.sum (ha.radius hf) hf).weaken
  filter_upwards [hb,hh] with n hn hu
  by_contra! hx
  exact hu ((hn (F n) (by omega)).mono (by omega))

theorem Lower.obstruction (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1) (hA : Base A)
    (hn : ¬ Fits A (load U)) (r : ℕ) : Obstruction α r A M := by
  obtain ⟨D,hd,c,hc⟩ := h.packing ha hl
  apply hd.obstruction hA _ r
  intro he
  exact hn ((hA.apply he (show PolynomiallyBounded (fun n => (n+2)^c) by fun_prop)).weaken hc)

theorem Transfer.no_obstruction (h : Transfer α U M) (ha : Base A)
    (hl : Fits A (load U)) (r : ℕ) : ¬ Obstruction α r A M := by
  rintro ⟨B,hB,hb⟩
  obtain ⟨P,hP,hp⟩ := h.cap r
  have hn : Fits A id := ha.poly (by fun_prop)
  have hu := ha.sum (ha.sum hn hl) (ha.poly hB)
  obtain ⟨n,hh,hs⟩ := ((hb _ (ha.apply hu hP)).and_eventually hp).exists
  have hv := hs (n+load U n+B n) (by omega) (by omega)
  exact (hh.bound (Nat.le_add_left ..) hv).false

theorem Profile.obstruction (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hA : Base A) (r : ℕ) :
    Obstruction α r A M ↔ ¬ Fits A (load U) :=
  ⟨fun ho hf => h.transfer.no_obstruction hA hf r ho,
    fun hn => h.lower.obstruction ha hl hA hn r⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
