module

public import QGCT.Masking.QuerySignalCloudScale

/-!
# Unrestricted precision schedules under sparse low-order switching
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

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

theorem CloudAt.fits (h : CloudAt α r) (hα : 0<α) (ha : Base A)
    (hm : EditTolerance b M) (hb : 0<b) (hb' : b<2) (hw : EvenCap W)
    (he : NonnegOn W E₀) (hp : PackingAt α r A (pair (ReadsAt W E₀) M)) :
    Fits A (allowance W E₀ r) := by
  obtain ⟨c,l,hc,hh⟩ := h
  obtain ⟨s,hs,ht⟩ := hw
  obtain ⟨β,hβ,hβ',hv⟩ := between_rates (b:=b) (by norm_num : (0:ℝ)<1) (by simpa using hb')
  obtain ⟨γ,hγ,hg⟩ := block_width hα hβ hβ' hc l
  let T := fun n => 2*(s n+1)*2^(c+l)
  apply blockMass_fits ha hc hγ (show PolynomiallyBounded T by unfold T;fun_prop)
    (Eventually.of_forall fun n => by unfold T;positivity) (fun _ => allowance_le)
  apply hp
  refine ⟨hiddenCost r,by unfold hiddenCost;fun_prop,?_⟩
  filter_upwards [hh,ht,hg,he,hm.sparse hb hβ hv] with n hu hd hx hε hm'
  let j := blockIndex c (width γ n) (T n) (allowance W E₀ r n)
  have hj : j ≤ width γ n := min_le_right ..
  have h₁ : c*(j+1) ≤ width α n := (Nat.mul_le_mul_left c (Nat.add_le_add_right hj 1)).trans hx.1
  have h₂ : width β n + (c*(j+1)+l) ≤ n := le_trans (by gcongr) hx.2
  obtain ⟨S,g,hg,hc',hg',hs',hS⟩ := hu j h₁
  have h₃ (f u : BooleanFunction n) (he : Noise.edits f u ≤ 2^(c*(j+1)+l)) : M n f u := by
    apply hm'
    apply (Nat.mul_le_mul_left _ he).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) h₂
  rcases Nat.eq_zero_or_pos j with hz|hj'
  · refine ⟨{g},g,by simp,hc',hg',?_,?_⟩
    · change 2^(2^j-1) ≤ _
      simp [hz]
    rintro _ (rfl : _ = _) _ (rfl : _ = _)
    refine ⟨?_,h₃ _ _ (hS _ hg _ hg).2⟩
    intro d c hc xs
    rw [sub_self,abs_zero]
    exact hε _ _ hc
  refine ⟨S,g,hg,hc',hg',(Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)).trans hs',?_⟩
  intro f hf u hu
  obtain ⟨h₄,h₅⟩ := hS _ hf _ hu
  exact ⟨h₄.near hd hε ((Nat.mul_le_mul_left _ h₅).trans (blockIndex_scaled hc hj')),
    h₃ _ _ h₅⟩

theorem CloudAt.classify (h : CloudAt α r) (hs : Sight α r M D) (hα : 0<α) (hl : α<1)
    (ha : Base A) (hc : Coverage A D) (hm : EditTolerance b M) (hb : 0<b) (hb' : b<2)
    (hw : EvenCap W) (he : NonnegOn W E₀) :
    DepthClassification α A r (pair (ReadsAt W E₀) M) (Fits A (allowance W E₀ r)) :=
  hs.classify hα hl ha hc (h.fits hα ha hm hb hb' hw he)

theorem CloudAt.hidden (h : CloudAt α r) (hα : 0 < α) (hb : b < 2) : HiddenRange α r b := by
  obtain ⟨c,l,hc,hh⟩ := h
  obtain ⟨β,hβ,hβ',hv⟩ := between_rates (b:=b) (by norm_num : (0:ℝ)<1) (by simpa using hb)
  obtain ⟨γ,hγ,hg⟩ := block_width hα hβ hβ' hc l
  refine ⟨β,γ,hβ,hγ,hv,?_⟩
  filter_upwards [hh,hg] with n hn hu
  obtain ⟨S,g,hg,hs,ht,hl,hS⟩ := hn _ hu.1
  refine ⟨S,g,hg,hs,ht,hl,?_⟩
  intro f hf u hu'
  obtain ⟨hx,hy⟩ := hS _ hf _ hu'
  refine ⟨hx,(Nat.mul_le_mul_left _ hy).trans ?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hu.2

theorem HiddenRange.full_one (hα : 0<α) (hl : α<1) (hb : b<2) : HiddenRange α 1 b :=
  (dense_cloud_one hα hl).hidden hα hb

theorem unrestricted_one (h : Sight α 1 M D) (hα : 0 < α) (hl : α < 1)
    (ha : Base A) (hc : Coverage A D) (hm : EditTolerance b M) (hb : 0<b) (hb' : b<2)
    (he : NonnegOn W E₀) (hw : EvenCap W) :
    DepthClassification α A 1 (pair (ReadsAt W E₀) M) (Fits A (allowance W E₀ 1)) :=
  (dense_cloud_one hα hl).classify h hα hl ha hc hm hb hb' hw he

end Coherent.Quotients.Fusion

end QGCT.Masking
