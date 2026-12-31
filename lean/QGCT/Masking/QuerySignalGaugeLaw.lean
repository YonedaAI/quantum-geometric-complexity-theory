module

public import QGCT.Masking.QuerySignalGaugeLower

/-!
# The sharp joint criterion under per-entry tolerances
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

theorem absent_allowance (h : ¬Present W r n) : allowance W E₀ r n = 2^n :=
  Nat.findGreatest_eq (fun t ht c hc => (h ⟨t,ht,c,hc⟩).elim)

theorem penalty_le_allowance : penalty W r n ≤ allowance W E₀ r n := by
  unfold penalty
  split
  · exact Nat.zero_le _
  rename_i h
  rw [absent_allowance h]

theorem allowance_zero_le : allowance W E₀ 0 n ≤ allowance W E₀ r n := by
  unfold allowance
  apply Nat.findGreatest_mono
  exact fun q h t ht c hc => h t ((Nat.pow_le_pow_right (by decide) (Nat.zero_le _)).trans ht) c hc
  exact le_rfl

/-- At a width with adequate measurements, moving from all positive even orders
to the adequate ones changes the raw allowance by at most a polynomial factor. -/
def Comparable (W : Schedule) (E : Gauge) (r : ℕ) :=
  ∃ D, PolynomiallyBounded D ∧ ∀ᶠ n in atTop, Present W r n →
    allowance W E r n ≤ D n * (allowance W E 0 n + 1)

theorem Comparable.fits (h : Comparable W E₀ r) (ha : Base A) :
    Fits A (allowance W E₀ r) ↔ Fits A (allowance W E₀ 0) ∧ Fits A (penalty W r) := by
  refine ⟨fun ht => ⟨ht.weaken (Eventually.of_forall fun _ => allowance_zero_le),
    ht.weaken (Eventually.of_forall fun _ => penalty_le_allowance)⟩,?_⟩
  rintro ⟨hu,hp⟩
  obtain ⟨B,hB,hb⟩ := h
  apply (ha.sum hp ((ha.poly hB).mult (ha.apply hu (show PolynomiallyBounded
    (fun x => x+1) by fun_prop)))).weaken
  filter_upwards [hb] with n hn
  by_cases hh : Present W r n
  · exact (hn hh).trans (Nat.le_add_left ..)
  rw [penalty,ite_eq_right hh]
  exact allowance_le.trans (Nat.le_add_right ..)

/-- Every shorter measurement is dominated in both power and precision by an
adequate one, whenever the latter exist. -/
def Dominated (W : Schedule) (E : Gauge) (r : ℕ) :=
  ∀ᶠ n in atTop, Present W r n → ∀ t ≥ 1, ∀ c, c+1 ∈ W n (2*t) →
    ∃ u ≥ 2^r, ∃ j ≥ c, j+1 ∈ W n (2*u) ∧ E n (2*u) (j+1) ≤ E n (2*t) (c+1)

theorem Dominated.comparable (h : Dominated W E₀ r) (he : NonnegOn W E₀) :
    Comparable W E₀ r := by
  refine ⟨fun _ => 1,by fun_prop,?_⟩
  filter_upwards [h,he] with n hn hh
  intro hp
  rw [one_mul]
  apply le_trans _ (Nat.le_succ _)
  apply Permitted.le _ allowance_le
  intro t ht c hc
  obtain ⟨u,hu,j,hj,hx,hy⟩ := hn hp t ht c hc
  have hl : (allowance W E₀ r n:ℝ) ≤ 2^n := by exact_mod_cast (allowance_le (W:=W)
    (E₀:=E₀) (r:=r) (n:=n))
  apply (sub_le_sub_left hy 1).trans
  apply (permitted_allowance hh u hu j hx).trans
  exact pow_le_pow_of_le_one (by rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]; exact hl)
    (sub_le_self _ (by positivity)) (Nat.succ_le_succ hj)

theorem unbounded_power_law (h : Sight α r M D) (hα : 0 < α) (hl : α < 1)
    (ha : Base A) (hc : Coverage A D) (hm : EditTolerance b M) (hb : 0<b) (hb' : b<2)
    (hr : HiddenRange α r b) (he : NonnegOn W E₀) (hw : EvenCap W)
    (ht : Comparable W E₀ r) :
    DepthClassification α A r (pair (ReadsAt W E₀) M) (Fits A (allowance W E₀ r)) := by
  apply h.classify hα hl ha hc
  intro hp
  exact (ht.fits ha).mpr ⟨hp.ambient ha hm hα hl.le hb hb' hw he,
    hr.penalty_fits hm he hb ha hp⟩

theorem unrestricted_zero (h : Sight α 0 M D) (hα : 0 < α) (hl : α < 1)
    (ha : Base A) (hc : Coverage A D) (hm : EditTolerance b M) (hb : 0<b) (hb' : b<2)
    (he : NonnegOn W E₀) (hw : EvenCap W) :
    DepthClassification α A 0 (pair (ReadsAt W E₀) M) (Fits A (allowance W E₀ 0)) :=
  h.classify hα hl ha hc fun hp => hp.ambient ha hm hα hl.le hb hb' hw he

end Coherent.Quotients.Fusion

end QGCT.Masking
