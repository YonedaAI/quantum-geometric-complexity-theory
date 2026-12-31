module

public import QGCT.Masking.QueryFusionCore

/-!
# Support-sensitive precision after structural compression

The ambient error must distinguish periods. The extra factor in the
power bound uses the quotient width and the full initial support.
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


theorem local_estimate (ha : 0 < α) (hq : Sparsify.Geometric Q a)
    (hb : (2:ℝ)^α ≤ b) (he : rate α (c+1) ≤ a*b^2) :
    ∃ C : ℝ, ∀ᶠ n in atTop, 0 ≤ 1/b^n ∧
      Sparsify.threshold (width α n) c (Q n) (1/b^n) ≤ C := by
  have hp : 0 < b := (by positivity : 0 < (2:ℝ)^α).trans_le hb
  obtain ⟨C,hC,hq⟩ := hq
  refine ⟨C,?_⟩
  filter_upwards [hq] with n hn
  refine ⟨by positivity,Sparsify.threshold_iff.mpr ⟨?_,?_⟩⟩
  · apply le_trans _ hC
    rw [one_div,inv_mul_eq_div]
    have hu : (2:ℝ)^width α n ≤ (2^α)^n := by
      simpa only [rate,zero_add,pow_one] using (rate_bounds ha 0 n).1
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
      (hu.trans (pow_le_pow_left₀ (by positivity) hb _)))
  rw [one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity),Dense.swapped b n 2]
  apply (rate_bounds ha (c+1) n).1.trans
  exact (pow_le_pow_left₀ (by unfold rate; positivity) he n).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hn.1 (by positivity))

theorem frame_estimate (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (hb : 2 ≤ b) (he : rate α (c+1) ≤ a*b^2) :
    ∃ C : ℝ, ∀ᶠ n in atTop, 0 ≤ 1/b^n ∧
      Sparsify.threshold (width α n) c (Q n) (1/b^n) ≤ C :=
  local_estimate ha hq ((Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) hl).trans (by rwa [Real.rpow_one])) he

theorem frame_rate (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (hb : 2 ≤ b) (he : rate α (c+1) ≤ a*b^2) :
    Pulls size (width α) c Q (fun n => 1/b^n) ∧
    Pulls batchSize (width α) c Q (fun n => 1/b^n) := by
  obtain ⟨_,h⟩ := frame_estimate ha hl hq hb he
  exact frame_core (linear_width hl) (wide ha) h

theorem sparse_one (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (hb : 2 ≤ b) (he : rate α (c+1) ≤ a*b^2) :
    Upper α (Joint.orders (Mixed.doubled W) (c+1)) (Joint.sparse W Q b) := by
  apply localize hl
  intro r K hK f g hh
  let A (n t : ℕ) := K n ≤ t ∧ c+1 ∈ W n t
  let T n := if h : ∃ t, A n t then h.choose else K n
  have hT (n) : K n ≤ T n := by
    unfold T
    split_ifs with h
    · exact h.choose_spec.1
    exact le_rfl
  have ht := Magnitude.scaled hK (t := T)
    (Eventually.of_forall fun n => (min_le_right ..).trans (hT n))
  have hs : ∀ᶠ n in atTop, Sparsify.Agrees (f n) (g n) (c+1) (T n) (Q n) (1/b^n) := by
    filter_upwards [hh] with n hn
    rcases hn.2 with hi|⟨⟨t,ht,hc⟩,hm⟩
    · intro E _
      rw [hi,Dense.distance,sub_self,abs_zero,zero_div]
      positivity
    have h : ∃ t, A n t := ⟨t,by omega,hc⟩
    have h' : c+1 ∈ W n (T n) := by
      rw [show T n = h.choose by simp [T,h]]
      exact h.choose_spec.2
    exact hm _ _ h'
  have hw : ∀ᶠ n in atTop, Shared (width α n) (r+1) (f n) (g n) := by
    filter_upwards [hs,hh,allowed hb,
      Noise.scale_large (Sparsify.divide ht (by decide : 0<2)) (2^r)] with n hn hg he hu
    exact ((observed hn).close (2*(T n/2)) (Nat.mul_div_le ..)).shared hu he hg.1
  have hF := hs.mono fun _ hn => observed hn
  have hG := hs.mono fun _ hn => observed hn.symm
  have hw' := hw.mono fun _ hn => hn.symm
  obtain ⟨hu,hv⟩ := frame_rate ha hl hq hb he
  have hm := (linear_width hl).poly
  have hid : PolynomiallyBounded id := by fun_prop
  exact ⟨⟨hu.shared gate hid hm (within hl) ht hw' hG,
    hu.shared gate hid hm (within hl) ht hw hF⟩,
    ⟨hv.shared price hid hm (within hl) ht hw' hG,
    hv.shared price hid hm (within hl) ht hw hF⟩⟩

theorem supported (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (ha' : 1 ≤ a) (hb : 2 ≤ b) (hw : Mixed.PrefixSmall W (adjust α (Real.sqrt a*b))) :
    Criterion α (Mixed.admitted (Mixed.doubled W) (adjust α (Real.sqrt a*b))) (Joint.sparse W Q b) := by
  refine ⟨?_,sparse_lower ha hl hq ha' hb hw⟩
  apply power
  intro c hc he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [admitted_iff ha (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at he
  exact sparse_one ha hl hq hb he

end Coherent.Quotients.Fusion

end QGCT.Masking
