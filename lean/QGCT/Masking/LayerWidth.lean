module

public import QGCT.Masking.LayerCounting

/-!
# Fitting large tensor classes below a fixed power of the input width

If D^(k+1) ≤ n^k then blocks of length at least n^(1/(2k+2))
fit eventually for any fixed block count. Every target power n^j
is exceeded by taking sufficiently many blocks.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments QGCT.Voting Filter

namespace Layers

variable {n k t s l : ℕ} {D : ℕ → ℕ}

def PowerOrder (D : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, D n ^ (k+1) ≤ n^k

theorem PowerOrder.poly (hd : PowerOrder D) : PolynomiallyBounded D := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨1,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with n hn hn'
  rw [pow_one]
  by_contra! h
  apply hn.not_gt
  exact (Nat.pow_le_pow_left h.le k).trans_lt
    (Nat.pow_lt_pow_right (by omega) (by omega))

theorem width_le (s t : ℕ) (hl : 0 < l) :
    count (s*l) t+s*l ≤ 4*(s+1)*max 1 t*l := by
  let u := max 1 t
  have hv : 1 ≤ u := le_max_left _ _
  have hu : t ≤ u := le_max_right _ _
  calc
    _ ≤ ((s*l+l)*u+l)*2+s*l := by unfold count trials; gcongr <;> omega
    _ ≤ ((s*l+l)*u+l*u)*2+s*l*u := by
      have h₁ : l ≤ l*u := Nat.le_mul_of_pos_right _ hv
      have h₂ : s*l ≤ s*l*u := Nat.le_mul_of_pos_right _ hv
      omega
    _ ≤ 4*(s+1)*u*l := by nlinarith [Nat.zero_le (s*l*u)]

theorem large_block (s : ℕ) (hn : ((2*(4*(s+1)))^(k+1)) ^ 2 < n)
    (hn' : 1 < n) (ht : t^(k+1) ≤ n^k) :
    ∃ l : ℕ, 0 < l ∧ count (s*l) t+s*l ≤ n ∧ n < l^((k+1)*2) := by
  let c := 4*(s+1)
  let q := max 1 t
  let l := n / (c*q)
  have hc : 0 < c := by unfold c; positivity
  have hq : q^(k+1) ≤ n^k := by
    unfold q
    rcases le_total 1 t with h|h
    · rwa [max_eq_right h]
    rw [max_eq_left h,one_pow]
    exact Nat.one_le_pow _ _ hn'.le
  have h₀ : n < c^(k+1) * (l+1)^(k+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (n^k))
    calc
      _ = n^(k+1) := (pow_succ _ _).symm
      _ < (c*q*(l+1))^(k+1) :=
        Nat.pow_lt_pow_left (Nat.lt_mul_div_succ _ (by unfold q; positivity)) (by omega)
      _ = q^(k+1) * (c^(k+1) * (l+1)^(k+1)) := by rw [mul_pow,mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  let C := (2*c)^(k+1)
  have hC : C^2 < n := hn
  have h₁ : C < n := (Nat.le_self_pow (by decide) _).trans_lt hC
  have hl : 0 < l := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_add,one_pow,mul_one] at h₀
    exact h₁.not_ge (h₀.le.trans (Nat.pow_le_pow_left (by omega : c ≤ 2*c) _))
  have h₂ : n < C * l^(k+1) := by
    apply h₀.trans_le
    unfold C
    rw [← mul_pow,← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  have h₃ : C ≤ l^(k+1) := by
    by_contra! h
    rw [sq] at hC
    exact hC.not_ge (h₂.le.trans (Nat.mul_le_mul_left _ h.le))
  refine ⟨l,hl,(width_le _ _ hl).trans ?_,?_⟩
  · exact Nat.mul_div_le _ _
  rw [pow_mul,sq]
  exact h₂.trans_le (Nat.mul_le_mul_right _ h₃)

theorem PowerOrder.exceeds (hD : PowerOrder D) (j : ℕ) :
    ∃ s, ∀ᶠ n in atTop, 2^s ≤ n ∧
      ∃ l, 0 < l ∧ count (s*l) (D n)+s*l ≤ n ∧ n^j < l^s := by
  obtain ⟨k,hk⟩ := hD
  let s := (k+1)*2*(j+1)
  refine ⟨s,?_⟩
  filter_upwards [hk,eventually_ge_atTop (2^s),eventually_gt_atTop 1,
    eventually_gt_atTop (((2*(4*(s+1)))^(k+1))^2)] with n hn ha hb hc
  obtain ⟨l,hl,hw,hm⟩ := large_block s hc hb hn
  refine ⟨ha,l,hl,hw,?_⟩
  unfold s
  rw [pow_mul]
  exact (Nat.pow_le_pow_right hb.le (Nat.le_succ j)).trans_lt
    (Nat.pow_lt_pow_left hm (by omega))

end Layers

end QGCT.Masking
