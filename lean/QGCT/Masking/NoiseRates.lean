module

public import QGCT.Masking.NoiseEven
public import QGCT.Masking.NoiseGap

/-!
# The order threshold survives a prescribed noise allowance

For half order t and N = 2^n set a = min(n,t). Allow total variation
a/(2N) at all positions through order 2t, or entrywise error
a/(8 N ⌈log₂(n+2)⌉) in the single tensor of order 2t.
Each notion preserves both polynomial classes exactly at the usual
n / log n order threshold, also for oscillating half orders.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

namespace Noise

variable {F G : Tables} {T R : ℕ → ℕ} {e : ℕ → ℝ}

theorem LogRoom.even_bounds (hd : LogRoom (fun n => 2*T n) R e)
    (h : ∀ᶠ n in atTop, EvenClose (F n) (G n) (T n) (e n)) :
    ∃ p : ℕ, ∀ᶠ n in atTop,
      size (F n) ≤ reconstruction n (n^p) (size (G n)) ∧
      batchSize (F n) ≤ reconstruction n (n^p) (batchSize (G n)) := by
  obtain ⟨p,hp⟩ := hd.1.resolves
  refine ⟨p,?_⟩
  filter_upwards [hp,h,hd.2,eventually_ge_atTop 1] with n hn hh hr h1
  obtain ⟨hs,L,hL,he,hR⟩ := hr
  have ht := hn.pos
  exact hh.transfer hL he hR hs (k := (2*T n - (R n+1))/2) (by omega) ht
    (pow_pos h1 _) ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans hn)

theorem LogRoom.even (hd : LogRoom (fun n => 2*T n) R e)
    (h : ∀ᶠ n in atTop, EvenClose (F n) (G n) (T n) (e n)) : Comparable F G := by
  obtain ⟨p,hp⟩ := hd.even_bounds h
  obtain ⟨q,hq⟩ := hd.even_bounds (h.mono fun _ hn => hn.symm)
  refine ⟨⟨fun hf => ?_,fun hg => ?_⟩,⟨fun hf => ?_,fun hg => ?_⟩⟩
  · exact (reconstruction_poly hf (B := fun n => n^q) (by fun_prop)).mono
      (hq.mono fun _ hn => hn.1)
  · exact (reconstruction_poly hg (B := fun n => n^p) (by fun_prop)).mono
      (hp.mono fun _ hn => hn.1)
  · exact (reconstruction_poly hf (B := fun n => n^q) (by fun_prop)).mono
      (hq.mono fun _ hn => hn.2)
  · exact (reconstruction_poly hg (B := fun n => n^p) (by fun_prop)).mono
      (hp.mono fun _ hn => hn.2)

def levels (n : ℕ) := Nat.clog 2 (n+2)

def entryAllowance (n t : ℕ) : ℝ :=
  ((min n t : ℕ) : ℝ) / (8 * levels n) / 2^n

def tvAllowance (n t : ℕ) : ℝ :=
  ((min n t : ℕ) : ℝ) / (2 * 2^n)

theorem levels_bound (n : ℕ) : n+2 ≤ 2^levels n :=
  Nat.le_pow_clog (by decide) _

theorem levels_pos (n : ℕ) : 0 < levels n := by
  by_contra! h
  have hh := levels_bound n
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
  omega

theorem reserve_scale (h : Scale T) :
    Scale (fun n => 2*T n - (min n (T n)+1)) := by
  obtain ⟨p,hp⟩ := h.resolves
  rw [scale_iff_bigO]
  apply ((scale_iff_bigO _).mp h).trans
  apply IsBigO.of_bound 2
  filter_upwards [hp] with n hn
  have ht := hn.pos
  simp only [Real.norm_natCast]
  exact_mod_cast (show T n ≤ 2*(2*T n-(min n (T n)+1)) by omega)

theorem tv_room (h : Scale T) : Room (fun n => 2*T n) (fun n => min n (T n)) :=
  ⟨reserve_scale h,Eventually.of_forall fun n => (min_le_left _ _).trans_lt
    (Nat.lt_two_pow_self.trans_le (by omega))⟩

theorem entry_room (h : Scale T) :
    LogRoom (fun n => 2*T n) (fun n => min n (T n)) (fun n => entryAllowance n (T n)) := by
  refine ⟨reserve_scale h,?_⟩
  filter_upwards [power_domination 2] with n hn
  have hp : (1:ℝ) ≤ levels n := by exact_mod_cast levels_pos n
  have he : entryAllowance n (T n) * 2^n = (min n (T n) : ℕ) / (8 * (levels n:ℝ)) := by
    rw [entryAllowance,div_mul_cancel₀ _ (by positivity)]
  rw [he]
  have hh : ((min n (T n) : ℕ) : ℝ) / (8 * levels n) ≤ (n:ℝ) :=
    (div_le_self (by positivity) (by linarith)).trans (Nat.cast_le.mpr (min_le_left _ _))
  refine ⟨(pow_le_pow_left₀ (by positivity) hh 2).trans_lt ?_,
    levels n,levels_pos n,hh.trans ?_,?_⟩
  · exact_mod_cast (show n^2 < 2*2^n by omega)
  · exact_mod_cast ((Nat.le_add_right n 2).trans (levels_bound n))
  rw [mul_div_cancel₀ _ (by positivity)]

def Preserves (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) → Comparable F G

theorem necessary {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}
    (h : Preserves P) (he : ∀ n f g, Agreement f g (2*T n) → P n f g) : Scale T := by
  rw [scale_iff_bigO]
  apply ((size_transfer_iff (fun n => 2*T n)).mp (fun f g hfg =>
    (h f g (Eventually.of_forall fun n => he _ _ _ (hfg n))).1)).trans
  exact IsBigO.of_bound 2 (Eventually.of_forall fun n => by simp)

theorem tv_order_iff (T : ℕ → ℕ) :
    Preserves (fun n f g => TVClose f g (2*T n) (tvAllowance n (T n))) ↔
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) := by
  rw [← scale_iff_bigO]
  constructor
  · intro h
    apply necessary h
    intro n f g ha S hs
    have hh : EntryClose f g (2*T n) 0 := by
      intro ℓ hℓ xs
      simp [ha _ hℓ]
    apply (hh.tvClose S hs).trans
    simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,tvAllowance]
    positivity
  exact fun h _ _ hfg => (tv_room h).tv hfg

theorem even_order_iff (T : ℕ → ℕ) :
    Preserves (fun n f g => EvenClose f g (T n) (entryAllowance n (T n))) ↔
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) := by
  rw [← scale_iff_bigO]
  constructor
  · intro h
    apply necessary h
    intro n f g ha xs
    rw [ha _ le_rfl,sub_self,abs_zero,zero_div,entryAllowance]
    positivity
  exact fun h _ _ hfg => (entry_room h).even hfg

end Noise

end QGCT.Masking
