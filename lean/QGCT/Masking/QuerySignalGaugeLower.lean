module

public import QGCT.Masking.QuerySignalGaugeMass

/-!
# Necessary allowance and order at every admissible complexity scale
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

theorem Fits.mult (hf : Fits A F) (hg : Fits A G) : Fits A (fun n => F n*G n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨d+c,?_⟩
  filter_upwards [hd,hc] with n hn hh
  rw [pow_add]
  exact Nat.mul_le_mul hn hh

theorem massBudget_fits (hA : Base A) (hD : PolynomiallyBounded D) (hγ : 0<γ)
    (h : Fits A (massBudget W E₀ D γ)) : Fits A (allowance W E₀ 0) := by
  obtain ⟨p,_,hp⟩ := wide hγ
  have h₁ := (hA.poly (show PolynomiallyBounded (fun n => 4*(D n+1)) by fun_prop)).mult
    (hA.apply h (show PolynomiallyBounded (fun n => n+1) by fun_prop))
  have h₂ := hA.apply h (show PolynomiallyBounded (fun n => n^p) by fun_prop)
  apply (hA.sum h₁ h₂).weaken
  filter_upwards [hp] with n hn
  unfold massBudget
  rcases le_total (allowance W E₀ 0 n / (4*(D n+1))) (2^width γ n) with he|he
  · rw [min_eq_left he]
    exact (Nat.lt_mul_div_succ _ (by positivity)).le.trans (Nat.le_add_right ..)
  rw [min_eq_right he,← pow_mul]
  exact allowance_le.trans ((Nat.pow_le_pow_right (by decide : 0<2) hn).trans (Nat.le_add_left ..))

theorem PackingAt.ambient (h : PackingAt α r A (pair (ReadsAt W E₀) M)) (ha : Base A)
    (hm : EditTolerance b M) (hα : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hb' : b < 2)
    (hw : EvenCap W) (he : NonnegOn W E₀) : Fits A (allowance W E₀ 0) := by
  obtain ⟨D,γ,hD,hγ,hd⟩ := hm.massAt hα hl hb hb' hw he r
  exact massBudget_fits ha hD hγ (h _ hd)

theorem Truncated.readsAt (h : Truncated r f g)
    (he : ∀ d, ∀ c ∈ W n d, 0 ≤ E₀ n d c) (hw : ¬Present W r n) :
    ReadsAt W E₀ n f g := by
  intro d c hc xs
  have hh : normalized f xs ^ c = normalized g xs ^ c := by
    cases c with
    | zero => simp
    | succ c =>
      apply congrArg (·^(c+1))
      apply congrArg (· / (2:ℝ)^n)
      apply h
      rcases Nat.even_or_odd d with hd|hd
      · left
        by_contra! hu
        obtain ⟨t,ht⟩ := hd
        rw [pow_succ] at hu
        exact hw ⟨t,by omega,c,by rw [show 2*t=d by omega];exact hc⟩
      exact .inr hd
  rw [hh,sub_self,abs_zero]
  exact he _ _ hc

theorem HiddenRange.penalty_fits (h : HiddenRange α r b) (hm : EditTolerance b M)
    (he : NonnegOn W E₀) (hb : 0<b) (ha : Base A)
    (hp : PackingAt α r A (pair (ReadsAt W E₀) M)) : Fits A (penalty W r) := by
  obtain ⟨β,γ,hβ,hγ,hv,ht⟩ := h
  let D := fun n => if Present W r n then 0 else 2^width γ n
  have hh : Fits A D := by
    apply hp
    refine ⟨hiddenCost r,by unfold hiddenCost;fun_prop,?_⟩
    filter_upwards [ht,hm.sparse hb hβ hv,he] with n hn hu he'
    obtain ⟨S,g,hg,hc,hg',hs,hs'⟩ := hn
    by_cases hx : Present W r n
    · refine ⟨{g},g,by simp,hc,hg',by simp [D,hx],?_⟩
      rintro _ (rfl : _ = _) _ (rfl : _ = _)
      refine ⟨?_,hu _ _ (hs' _ hg _ hg).2⟩
      intro d c hc xs
      rw [sub_self,abs_zero]
      exact he' _ _ hc
    refine ⟨S,g,hg,hc,hg',by simpa only [D,ite_eq_right hx] using hs,?_⟩
    intro f hf v hv
    obtain ⟨h₁,h₂⟩ := hs' f hf v hv
    exact ⟨h₁.readsAt he' hx,hu f v h₂⟩
  obtain ⟨c,_,hc⟩ := wide hγ
  apply (ha.apply hh (show PolynomiallyBounded (fun n => n^c) by fun_prop)).weaken
  filter_upwards [hc] with n hn
  unfold penalty D
  split
  · exact Nat.zero_le _
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hn

end Coherent.Quotients.Fusion

end QGCT.Masking
