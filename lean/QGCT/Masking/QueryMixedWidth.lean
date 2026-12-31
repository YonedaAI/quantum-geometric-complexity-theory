module

public import QGCT.Masking.QueryMixedPrecision
public import QGCT.Masking.NoiseOrderLower

/-!
# Many tables with exact low-order and robust high-order agreement

The adjustable constant P limits the localized slice to at most
one P-th of the input bits. The logarithmic size lower bound loses
only a constant factor in its exponent.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Mixed

variable {n d m r t P D : ℕ} {U : Set ℕ}

def budget (n D : ℕ) := Oscillation.cost n D + (easyBudget n + (n*2+1)+1)+8

def amplitude (n D L : ℕ) : ℝ := 2*(2^L * (overhead n D:ℝ))

theorem finite (hm : 0 < m) (D : ℕ)
    (he : Magnitude.extent U (2*t*m+m+r+1) = t) :
    let n := 2*t*m+m+r+1
    ∃ f g : BooleanFunction n, Magnitude.Signed U f g ∧
      Band f g D (amplitude n D (2*t*m+m)) ∧ size g ≤ budget n D ∧
      2^m ≤ classExponent n (batchSize f) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let n := 2*t*m+m+r+1
  obtain ⟨u,hu,hg⟩ := Oscillation.reference (m+r) D
  let F := fun a : BooleanFunction m => Noise.balance (splice (2*t) u a)
  let z : BooleanFunction m := fun _ => false
  have hi : Function.Injective F :=
    (Noise.balance_injective _).comp (splice_injective _ _)
  have hh : 2^(2^m) ≤ (Set.range F).ncard := by
    rw [Set.ncard_range_of_injective hi]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Noise.class_lower _ hh
  refine ⟨F a,F z,?_,?_,?_,ha⟩
  · have hl := Nat.le_mul_of_pos_right (2*t) hm
    exact Magnitude.balanced_signed (splice_sample (2*t) u a z) he (by omega)
  · exact (splice_band _ hg a z (Nat.le_succ _)).balance (by positivity)
  apply (Magnitude.balanced_size _).trans
  apply (Nat.add_le_add_right (splice_cost (2*t) u) 4).trans
  have hc : Oscillation.cost (m+r) D ≤ Oscillation.cost n D := by
    have hl : m+r ≤ n := by unfold n; omega
    unfold Oscillation.cost evalCost stepCost
    gcongr
  have ho := evalCost_le_easyBudget (N := n) (k := 2*t) (m := m) (by unfold n; omega)
  have hr : r ≤ n := by unfold n; omega
  change _ ≤ budget n D
  unfold budget
  omega

def hidden (n t P : ℕ) := (n-1)/(2*t+1)/P

theorem fits (n t P : ℕ) :
    P * (2*t*hidden n t P + hidden n t P) ≤ n-1 := by
  let m := hidden n t P
  change P * (2*t*m+m) ≤ _
  rw [show P*(2*t*m+m) = (2*t+1)*(P*m) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans (Nat.mul_div_le _ _)

theorem hidden_le (hP : 0 < P) (n t : ℕ) :
    2^(n/(t+1)) ≤ ((2^hidden n t P)^P * 2^P)^2 * 4 := by
  apply (Magnitude.hidden_le n t).trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh := Nat.lt_mul_div_succ ((n-1)/(2*t+1)) hP
  rw [Nat.mul_succ,mul_comm P] at hh
  exact hh.le

theorem width (hP : 0 < P) (n D : ℕ) (U : Set ℕ) :
    let t := Magnitude.extent U n
    let m := hidden n t P
    ∃ f g : BooleanFunction n, Magnitude.Signed U f g ∧
      Band f g D (amplitude n D (2*t*m+m)) ∧ size g ≤ budget n D ∧
      2^m ≤ classExponent n (batchSize f) := by
  intro t m
  rcases Nat.eq_zero_or_pos m with hm|hm
  · refine ⟨Noise.emptyTable n,Noise.emptyTable n,fun _ _ _ => rfl,
      fun _ _ _ => Or.inl rfl,?_,?_⟩
    · apply (Circuits.Synthesis.const (s := Circuits.inputs n) false).complexity_le.trans
      unfold budget
      omega
    simp [hm,classExponent]
  have hh : 2*t*m+m ≤ n-1 :=
    (Nat.le_mul_of_pos_left _ hP).trans (fits n t P)
  have he : 2*t*m+m+(n-1-(2*t*m+m))+1 = n := by omega
  have h := finite (r := n-1-(2*t*m+m)) (U := U) (t := t) hm D (by rw [he])
  dsimp only at h
  rwa [he] at h

end Coherent.Mixed

end QGCT.Masking
