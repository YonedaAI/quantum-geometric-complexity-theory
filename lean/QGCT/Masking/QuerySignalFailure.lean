module

public import QGCT.Masking.QuerySignalDepth

/-!
# A robust exponential obstruction whenever the precise data miss the critical order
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

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

theorem HiddenRange.missing (h : HiddenRange α r b) (hm : EditTolerance b M)
    (ha : 0<a) (hb : 0<b) (W : Schedule) :
    ∃ L, MassAt α r (pair (Mixed.Reads W a) M) L ∧ ∃ c : ℕ,
      ∀ᶠ n in atTop, penalty W r n ≤ (L n + 2)^c := by
  obtain ⟨β,γ,hβ,hγ,he,ht⟩ := h
  let D := fun n => if Present W r n then 0 else 2^width γ n
  refine ⟨D,⟨hiddenCost r,by unfold hiddenCost; fun_prop,?_⟩,?_⟩
  · filter_upwards [ht,hm.sparse hb hβ he] with n hn hu
    obtain ⟨S,g,hg,hc,hg',hs,hh⟩ := hn
    by_cases hp : Present W r n
    · refine ⟨{g},g,by simp,hc,hg',by simp [D,hp],?_⟩
      rintro _ (rfl : _ = _) _ (rfl : _ = _)
      refine ⟨?_,hu _ _ (hh _ hg _ hg).2⟩
      intro d c hc xs
      rw [sub_self,abs_zero,zero_div]
      positivity
    refine ⟨S,g,hg,hc,hg',by simpa only [D,ite_eq_right hp] using hs,?_⟩
    intro f hf v hv
    obtain ⟨h₁,h₂⟩ := hh f hf v hv
    exact ⟨h₁.reads ha hp,hu f v h₂⟩
  obtain ⟨c,_,hc⟩ := wide hγ
  refine ⟨c,?_⟩
  filter_upwards [hc] with n hn
  unfold penalty D
  split
  · exact Nat.zero_le _
  apply (Nat.pow_le_pow_right (by decide : 0<2) hn).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_add_right ..) _

theorem HiddenRange.missed_gaps (h : HiddenRange α r b) (hm : EditTolerance b M)
    (ha : 0<a) (hb : 0<b) (W : Schedule) :
    ∃ B, PolynomiallyBounded B ∧ ∃ p : ℕ, 0<p ∧ ∀ᶠ n in atTop, ¬ Present W r n →
      Gap (pair (Mixed.Reads W a) M) n (width α n) r (B n) (fraction p n) (fraction p n) := by
  obtain ⟨D,hd,c,hc⟩ := h.missing hm ha hb W
  obtain ⟨B,hB,hb'⟩ := hd.gaps
  obtain ⟨p,hp,ht⟩ := radius_exponent c
  refine ⟨B,hB,p,hp,?_⟩
  filter_upwards [hb',hc,ht] with n hn hu hh
  intro hx
  rw [penalty,ite_eq_right hx] at hu
  have hv := hh _ hu
  exact (hn (fraction p n) (by omega)).mono (by omega)

theorem HiddenRange.everywhere (h : HiddenRange α r b) (hm : EditTolerance b M)
    (ha : 0<a) (hb : 0<b) (hw : ∀ᶠ n in atTop, ¬ Present W r n) :
    Everywhere α r (pair (Mixed.Reads W a) M) := by
  obtain ⟨B,hB,p,hp,hh⟩ := h.missed_gaps hm ha hb W
  exact ⟨B,hB,p,hp,(hh.and hw).mono fun _ hn => hn.1 hn.2⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
