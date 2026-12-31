module

public import QGCT.Masking.QueryBitScale

/-!
# A quantitative deficit from half the explicit table

For list length m with m(n+2) ≤ (n+2)^d, the sharp finite packing
estimate remains available with the reciprocal parameter
n+2−2d⌈log₂(n+2)⌉². This tends to the whole original width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Cslib.QueryComplexity QGCT.Batch

namespace Coherent.Binary

def digits (n : ℕ) := Nat.clog 2 (n+2)

def deficit (n d : ℕ) := 2*d*(digits n)^2

def parameter (n d : ℕ) := n+2 - deficit n d

theorem digits_pos (n : ℕ) : 0 < digits n :=
  Nat.clog_pos (by decide) (by omega)

theorem digits_bound (n : ℕ) : n+2 ≤ 2^digits n :=
  Nat.le_pow_clog (by decide) _

theorem digits_upper (n : ℕ) : 2^digits n ≤ 2*(n+1) := by
  have he := Nat.pow_pred_clog_lt_self 2 (show 1 < n+2 by omega)
  rw [← Nat.succ_pred_eq_of_pos (digits_pos n),pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ he)

theorem digits_order (n : ℕ) : n+1 ≤ 2*digits n*halfOrder n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (show 2^(n+1) ≤ (n+2)^(2*halfOrder n) from resolves n).trans
  rw [show 2*digits n*halfOrder n = digits n*(2*halfOrder n) by ring,pow_mul 2]
  exact Nat.pow_le_pow_left (digits_bound n) _

theorem digits_atTop : Tendsto digits atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hn.trans ((Nat.le_add_right n 2).trans (digits_bound n)))

theorem parameter_room (d r : ℕ) : ∀ᶠ n in atTop, r * deficit n d < n+1 := by
  filter_upwards [digits_atTop.eventually (power_domination 3),
    digits_atTop.eventually (eventually_ge_atTop (4*r*d))] with n hn hd
  have hh := Nat.mul_le_mul_right ((digits n)^2) hd
  rw [show digits n * digits n ^ 2 = digits n ^ 3 by ring] at hh
  have hu := hh.trans_lt (hn.trans_le (digits_upper n))
  unfold deficit
  nlinarith only [hu]

theorem integer_bernoulli (k b r : ℕ) :
    (k+r*b)*k^r ≤ k*(k+b)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,← mul_assoc k ((k+b)^r)]
    apply le_trans _ (Nat.mul_le_mul_right (k+b) ih)
    have h : (k+(r+1)*b)*k ≤ (k+r*b)*(k+b) := by nlinarith only [Nat.zero_le (r*b^2)]
    convert Nat.mul_le_mul_right (k^r) h using 1 <;> ring

theorem parameter_power {n d m : ℕ} (hd : 0 < d) (hk : 0 < parameter n d)
    (hm : m*(n+2) ≤ (n+2)^d) :
    m*(n+2)*parameter n d ^ halfOrder n ≤ (n+2)^halfOrder n := by
  let b := deficit n d
  let k := parameter n d
  let r := (n+1)/b
  let e := d*digits n
  have hb : 0 < b := mul_pos (by positivity) (pow_pos (digits_pos n) _)
  have he : k+b = n+2 := by unfold k parameter b; unfold parameter at hk; omega
  have hr : k ≤ r*b := by
    have hu := Nat.lt_mul_div_succ (n+1) hb
    rw [mul_add,mul_one,mul_comm b] at hu
    change n+1 < r*b+b at hu
    omega
  have hp : 2*k^r ≤ (n+2)^r := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← he]
    apply le_trans _ (integer_bernoulli k b r)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht : r*e ≤ halfOrder n := by
    apply Nat.le_of_mul_le_mul_left _ (mul_pos (by decide : 0 < 2) (digits_pos n))
    rw [show 2*digits n*(r*e) = b*r by unfold b deficit e; ring]
    exact (Nat.mul_div_le _ _).trans (digits_order n)
  have hi : m*(n+2) ≤ 2^e := by
    rw [show e = digits n*d by unfold e; ring,pow_mul]
    exact hm.trans (Nat.pow_le_pow_left (digits_bound n) _)
  have hh := Nat.pow_le_pow_left hp e
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le ht
  rw [hl,pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ hi).trans hh)
    (Nat.pow_le_pow_left (by omega : k ≤ n+2) _)

theorem parameter_threshold {n d m : ℕ} (hd : 0 < d) (hk : 0 < parameter n d)
    (hm : m*(n+2) ≤ (n+2)^d) :
    m^2 * parameter n d ^ (2*halfOrder n) ≤ 2^(n+1) := by
  have ht := (resolves n).pos
  have hi : (n+2)^(2*(halfOrder n-1)) < 2^(n+1) := by
    apply lt_of_not_ge
    intro he
    exact (Nat.sub_lt ht Nat.one_pos).not_ge ((order_iff ..).mpr he)
  have hh := Nat.pow_le_pow_left (parameter_power hd hk hm) 2
  apply le_trans _ hi.le
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (n+2)^2)
  rw [← pow_add,show 2*(halfOrder n-1)+2 = halfOrder n*2 by omega,pow_mul (n+2)]
  rw [mul_comm 2 (halfOrder n),pow_mul]
  apply le_trans _ hh
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem costly_at {n d m : ℕ} (hd : 0 < d) (hk : 0 < parameter n d) (hp : 0 < m)
    (hm : m*(n+2) ≤ (n+2)^d) (u : BooleanFunction n) (z : Fin m → BitString n) :
    CostlyLow (labelled u z) (halfOrder n) (parameter n d) := by
  have ht := parameter_threshold hd hk hm
  refine ⟨fun _ _ h => h.natural hp hk ht,fun N e R hR x hx => ?_⟩
  have hu := forces_natural e hR hx hp hk ht
  refine ⟨hu,?_⟩
  have he := (Nat.cast_lt (α := ℝ)).mpr hu
  rw [Nat.cast_mul,Nat.cast_sub hk] at he
  push_cast at he
  exact he.trans_le (mul_le_mul_of_nonneg_left (partial_price R x) (Nat.cast_nonneg _))

theorem quantitative_lower {M : ℕ → ℕ} (hm : PolynomiallyBounded M)
    (hp : ∀ᶠ n in atTop, 0 < M n) :
    ∃ d : ℕ, ∀ᶠ n in atTop, 0 < parameter n d ∧
      ∀ u : BooleanFunction n, ∀ z : Fin (M n) → BitString n,
        CostlyLow (labelled u z) (halfOrder n) (parameter n d) := by
  obtain ⟨d,hd⟩ := hm
  refine ⟨d+1,?_⟩
  filter_upwards [hd,hp,parameter_room (d+1) 1] with n hn hpn h
  rw [one_mul] at h
  have hk : 0 < parameter n (d+1) := by unfold parameter; omega
  refine ⟨hk,costly_at (Nat.succ_pos _) hk hpn ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_left (by omega) d))

end Coherent.Binary

end QGCT.Masking
