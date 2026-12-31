module

public import QGCT.Masking.NoiseMaskDegree

/-!
# Adding one coordinate kills all odd moments

Toggling the output with a fresh bit extends equality of a single
even tensor to equality at all orders through the next odd order.
In particular a degree at most r+1 reference admits a full hidden
truth table up to order 2^(r+1)−1.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n r m k d : ℕ} {f g : BooleanFunction n}

def balance (f : BooleanFunction n) (x : BitString (n+1)) := x 0 ^^ f (rest x)

theorem balance_injective (n : ℕ) : Function.Injective (@balance n) := by
  intro f g h
  funext x
  simpa [balance] using congrFun h (push false x)

theorem Low.balance (h : Low (r+2) f) : Low (r+2) (Noise.balance f) := by
  have hw : Low (r+2) (fun x : BitString (n+1) => x 0) := by
    intro v
    have he : diff (fun x : BitString (n+1) => x 0) v = fun _ => v 0 := by
      funext x
      simp [diff,combine,translates,shift]
    rw [he]
    exact Low.const _ _
  exact hw.add (h.pullback rest rest_shift)

theorem balance_moment (f : BooleanFunction n) (xs : Fin d → BitString (n+1)) :
    zmoment (balance f) xs =
    (∑ b : Bool, zs b ^ d) * (∏ i, zs (xs i 0)) * zmoment f (rest ∘ xs) := by
  let e : Bool × BitString n ≃ BitString (n+1) :=
    ⟨fun u => push u.1 u.2,fun a => (a 0,rest a),fun _ => by simp, push_rest⟩
  have he (b : Bool) (a : BitString n) :
      (∏ i, zs (balance f (shift (push b a) (xs i)))) =
        (∏ i, zs (xs i 0)) * zs b ^ d * ∏ i, zs (f (shift a (rest (xs i)))) := by
    have hh (i) : shift (push b a) (xs i) 0 = (xs i 0 ^^ b) := rfl
    simp only [balance,hh,rest_shift,rest_push,zs_xor,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin]
  rw [zmoment,← Equiv.sum_comp e,Fintype.sum_prod_type]
  change (∑ b, ∑ a, ∏ i, zs (balance f (shift (push b a) (xs i)))) = _
  simp only [he,← mul_sum,← sum_mul,zmoment,Function.comp_apply]
  ring

theorem balance_agree (h : EvenAgreement f g k) :
    Agreement (balance f) (balance g) (2*k+1) := by
  intro d hd xs
  rw [← zmoment_cast,← zmoment_cast,balance_moment,balance_moment]
  rcases Nat.even_or_odd d with he|ho
  · have hh : d ≤ 2*k := by obtain ⟨a,ha⟩ := he; omega
    rw [lower_zmoment h hh he]
  have hh : ∑ b : Bool, zs b ^ d = 0 := by simp [ho.neg_one_pow]
  rw [hh,zero_mul,zero_mul,zero_mul]

theorem balanced_odd (f : BooleanFunction n) (hd : Odd d)
    (xs : Fin d → BitString (n+1)) : moment (balance f) xs = 0 := by
  have hh : ∑ b : Bool, zs b ^ d = 0 := by simp [hd.neg_one_pow]
  rw [← zmoment_cast,balance_moment,hh,zero_mul,zero_mul,Int.cast_zero]

theorem many_degree_balanced (hm : 0 < m) (hfit : 2^r*m+1 ≤ n) :
    ∃ g : BooleanFunction n, Low (r+2) g ∧
      2^(2^m) ≤ {f : BooleanFunction n | Agreement f g (2^(r+1)-1) ∧
        ∀ d, Odd d → ∀ xs : Fin d → BitString n, moment f xs = moment g xs}.ncard := by
  let k := 2^r-1
  have hk : k+1 = 2^r := Nat.sub_add_cancel (show 0 < 2^r by positivity)
  have hk' : k < 2^r := by omega
  have he : 2^(r+1)-1 = 2*k+1 := by rw [pow_succ];omega
  have hh : k*m+m+1 ≤ n := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,hk];exact hfit
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hh
  let _ : NeZero m := ⟨hm.ne'⟩
  let b := wordBasis m
  let u := pad p ∘ balance ∘ oddMasked b 0 k
  refine ⟨pad p (balance (oddBit b 0 k)),(oddBit_degree b 0 hk').balance.pad p,?_⟩
  have hi : Function.Injective u :=
    (pad_injective _ _).comp ((balance_injective _).comp (oddMasked_injective _ _ _))
  have hc : (Set.range u).ncard = 2^(2^m) := by
    rw [Set.ncard_range_of_injective hi]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc,he]
  apply Set.ncard_mono
  rintro _ ⟨f,rfl⟩
  refine ⟨(balance_agree (k := k) (odd_even_moment b 0 f)).pad p,fun d hd xs => ?_⟩
  simp only [u,Function.comp_apply,moment_pad,balanced_odd _ hd]

theorem many_degree (hm : 0 < m) (hfit : 2^r*m+1 ≤ n) :
    ∃ g : BooleanFunction n, Low (r+2) g ∧
      2^(2^m) ≤ {f : BooleanFunction n | Agreement f g (2^(r+1)-1)}.ncard := by
  obtain ⟨g,hg,h⟩ := many_degree_balanced hm hfit
  exact ⟨g,hg,h.trans (Set.ncard_mono fun _ hv => hv.1)⟩

theorem many_odd (hn : 0 < n) (hd : Odd d) (r : ℕ) :
    ∃ g : BooleanFunction n, Low (r+2) g ∧
      2^(2^(n-1)) ≤ {f : BooleanFunction n | ∀ xs : Fin d → BitString n,
        moment f xs = moment g xs}.ncard := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨balance (emptyTable m),(Low.empty _).balance,?_⟩
  have hc : (Set.range (@balance m)).ncard = 2^(2^(m+1-1)) := by
    rw [Set.ncard_range_of_injective (balance_injective m)]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨f,rfl⟩ xs
  rw [balanced_odd f hd,balanced_odd _ hd]

end Noise

end QGCT.Masking
