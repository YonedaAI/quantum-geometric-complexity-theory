module

public import QGCT.Masking.QueryFusionCriterion

/-!
# One interpolation family for all measurements on a shared quotient

The localization fraction is chosen once. Every retained order is
matched exactly on the quotient. Its embedding into the ambient
space preserves each normalized moment.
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

theorem envelope (ha : 0 < α) (hl : α ≤ 1) (hd : PolynomiallyBounded D) (hb : 1 < b) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ n in atTop, ∀ L, P*L ≤ width α n-1 →
      Mixed.amplitude (width α n) (D n) L ≤ b^(width α n) := by
  have hs : 1 < Real.sqrt b := (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact hb)
  have hm := (linear_width hl).poly
  obtain ⟨P,hP⟩ := pow_unbounded_of_one_lt 2 hs
  have hw : PolynomiallyBounded (fun n => 2*Mixed.overhead (width α n) (D n)) := by
    unfold Mixed.overhead Oscillation.mass
    fun_prop
  refine ⟨P,Nat.pos_of_ne_zero (fun h => by subst P; norm_num at hP),?_⟩
  filter_upwards [(wide ha).growth hw hs] with n hn
  intro L hL
  have hh : (2:ℝ)^L ≤ (Real.sqrt b)^width α n := by
    apply (pow_le_pow_left₀ (by norm_num) hP.le _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ hs.le (hL.trans (Nat.sub_le _ _))
  push_cast at hn
  rw [Mixed.amplitude,mul_left_comm]
  apply (mul_le_mul hh hn (by positivity) (by positivity)).trans
  rw [← mul_pow,← sq,Real.sq_sqrt (by positivity)]

theorem pull (h : Keeps (width α) id r M) (hl : α ≤ 1)
    (F G : Family (width α)) (he : ∀ᶠ n in atTop, ∀ P : Chart n (width α n),
      M n (F n ∘ P.drop) (G n ∘ P.drop)) (hg : Small size G) : Small batchSize F := by
  let P n := (chart_of_le (within hl n)).some
  have hw (n) : Tree (width α n) r (G n ∘ (P n).drop) :=
    Tree.fixed (P := P n) (fun _ _ he => congrArg (G n) he) r
  have hm := (linear_width hl).poly
  have hs : Small size (N := id) (fun n => G n ∘ (P n).drop) :=
    gate.change hm (by fun_prop) hg _ (fun n => (P n).down)
  have hf := h.restrict (fun n => F n ∘ (P n).drop) _ (he.mono fun n hn => ⟨hw n,hn (P n)⟩) hs
  have hh := price.change (by fun_prop) hm hf _ (fun n => (P n).up)
  unfold Small at *
  apply hh.mono_of_le
  intro n
  have hi : (F n ∘ (P n).drop) ∘ (P n).lift = F n := funext fun x =>
    congrArg (F n) ((P n).section_id x)
  exact (congrArg batchSize hi).symm.le

theorem Lower.necessary (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hp : Keeps (width α) id r M) : Enough U := by
  obtain ⟨a,ha',D,hd,hD⟩ := h
  obtain ⟨P,hP,hu⟩ := envelope ha hl hd ha'
  let m := width α
  let t n := Magnitude.extent (U n) (m n)
  let L n := Mixed.hidden (m n) (t n) P
  choose f g he hb hg hf using fun n => Mixed.width hP (m n) (D n) (U n)
  have hm : PolynomiallyBounded m := (linear_width hl).poly
  have hs : Small size g := by
    unfold Small
    apply (show PolynomiallyBounded (fun n => Mixed.budget (m n) (D n)) from ?_).mono_of_le hg
    unfold Mixed.budget Oscillation.cost evalCost stepCost easyBudget
    fun_prop
  have hh := pull hp hl f g (by
    filter_upwards [hD,hu] with n hn hw
    exact fun Q => hn Q _ _ (he n) (Joint.band_mono (hb n) le_rfl (hw _ (Mixed.fits ..)))) hs
  have hM : PolynomiallyBounded (fun n => 2^(L n)) := (log_poly hm hh).mono_of_le hf
  have ht : PolynomiallyBounded (fun n => 2^(m n/(t n+1))) :=
    (show PolynomiallyBounded (fun n => ((2^(L n))^P*2^P)^2*4) by fun_prop).mono_of_le
      fun _ => Mixed.hidden_le hP _ _
  obtain ⟨A,hA,hW⟩ := wide ha
  apply (scale_iff_bigO (Magnitude.depth U)).mp
  apply (show PolynomiallyBounded (fun n => (2^(m n/(t n+1))*2)^A) by fun_prop).mono
  exact hW.mono fun _ hn => extent_bound hA hn

theorem Criterion.sharp (h : Criterion α U M) (ha : 0 < α) (hl : α ≤ 1) (r : ℕ) :
    (Preserves size (width α) id r M ↔ Enough U) ∧
      (Preserves batchSize (width α) id r M ↔ Enough U) :=
  ⟨⟨fun hp => h.lower.necessary ha hl (.inl hp),fun hu => (h.upper.sufficient hu r).1⟩,
    ⟨fun hp => h.lower.necessary ha hl (.inr hp),fun hu => (h.upper.sufficient hu r).2⟩⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
