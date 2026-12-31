module

public import QGCT.Masking.QuerySignalBridgeCost

/-!
# Joint circuit transfer from one coarse even tensor and variable precision data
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

/-- The coarse sensor sees one even tensor. D is measured after r derivatives. -/
def Sight (α : ℝ) (r : ℕ) (M : Magnitude.Tests) (D : ℕ → ℕ) :=
  ∀ᶠ n in atTop, 2*D n ≤ n+1 ∧ (0 < D n → ∀ f g, M n f g →
    ∃ δ : ℝ, δ*2^width α n ≤ 1 ∧ Near f g 1 (2^(r+1)*D n) δ)

theorem Sight.transfer (h : Sight α r M D) (hα : 0 < α) (hl : α < 1) (W : Schedule)
    (E : Gauge) : Budgeted α r (pair (ReadsAt W E) M)
      (fun n => allowance W E r n + 2^(n/(D n+1))) := by
  obtain ⟨p,hp⟩ := margin hα hl
  refine ⟨fun x => tableBound x 1 + tableBound x (2*p) + bridgeCost x (ceiling x 1) r x,?_,?_⟩
  · have h₁ := tableBound_poly 1
    have h₂ := tableBound_poly (2*p)
    have h₃ := bridgeCost_poly r (show PolynomiallyBounded (fun x => x) by fun_prop)
    fun_prop
  filter_upwards [hp,h] with n hn hh
  intro x hx he f g hg hm
  have hq : allowance W E r n ≤ x := (Nat.le_add_right ..).trans he
  have hu : 2^(n/(D n+1)) ≤ x := (Nat.le_add_left ..).trans he
  rcases Nat.eq_zero_or_pos (D n) with hz|hk
  · exact (small_order hx hu (by omega : D n < 1)).weaken (by omega)
  have hw := within hl.le n
  by_cases ht : 2*(2*D n)*allowance W E r n*2^width α n < 2^n
  · obtain ⟨δ,hδ,hv⟩ := hh.2 hk f g hm.2
    have hb := (hm.1.evidence r).bridge hg hv hk hδ ht
    have hc : Resolves (width α n) (ceiling x 1) (D n) := by
      simpa only [Nat.div_one] using ceiling_resolves hu hw (by decide : 0 < 1) hk
    exact (hb.both (lt_of_lt_of_le (by decide) (ceiling_two hu (by decide))) hc hw hx hq).weaken
      (Nat.le_add_left ..)
  have hf := excess hw hn hx hq (le_trans (le_of_not_gt ht)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hh.1))))
  exact (complete_bound hx hf).weaken (by omega)

theorem Sight.classify (h : Sight α r M D) (hα : 0 < α) (hl : α < 1)
    (ha : Base A) (hc : Coverage A D)
    (hp : PackingAt α r A (pair (ReadsAt W E₀) M) → Fits A (allowance W E₀ r)) :
    DepthClassification α A r (pair (ReadsAt W E₀) M) (Fits A (allowance W E₀ r)) := by
  have hh := (fits_bits ha).mpr hc
  exact ((h.transfer hα hl W E₀).classify ha (fun ht => ha.sum (hp ht) hh)).iff
    ⟨fun ht => ht.weaken (Eventually.of_forall fun _ => Nat.le_add_right ..),
     fun ht => ha.sum ht hh⟩

theorem comparison_sight (hα : 0 < α) (hv : 1 < v) (hb : (2:ℝ)^α ≤ b) (r : ℕ) :
    Sight α r (comparisons v b) (fun n => n/2) := by
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun n => 2*(2^(r+1)*(n/2)))
    by fun_prop) zero_lt_one hv] with n hn
  refine ⟨by omega,fun _ f g h => ⟨1/b^n,?_,?_⟩⟩
  · have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    have hu := (rate_bounds hα 0 n).1
    simp only [rate,Nat.zero_add,pow_one] at hu
    exact hu.trans (pow_le_pow_left₀ (by positivity) hb n)
  intro xs
  rw [discrepancy]
  apply h.entry
  rw [Nat.cast_one,mul_one]
  rw [one_pow,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hn
  exact hn

theorem half_covers (ha : Base A) : Coverage A (fun n => n/2) :=
  (base_covers ha).mono (c := 2) (Eventually.of_forall fun n => by simp only [id_eq]; omega)

end Coherent.Quotients.Fusion

end QGCT.Masking
