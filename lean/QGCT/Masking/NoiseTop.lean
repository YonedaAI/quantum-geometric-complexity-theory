module

public import QGCT.Masking.NoisePairing

/-!
# A sharp cutoff for the highest Boolean degree layer

If g has degree at most r and d is a multiple of 2^r, normalized
entry error below 2d/N forces f xor g to have degree strictly below r.
One point flip is a matching obstruction around every such g for
r ≤ n and d ≤ N. The proof also allows extra periods of f xor g.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n d k r : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem EntryClose.low (h : EntryClose f g (2^r*k) ε) (hg : Low (r+1) g)
    (hd : d ≤ 2^n) (hm : d ≤ 2^r * k * multiplicity (combine f g))
    (he : ε < 2 * (d:ℝ) / 2^n) : Low r (combine f g) := by
  induction r generalizing f g with
  | zero =>
    by_contra hn
    obtain ⟨m,hk,xs,hx⟩ := constant_gap hg hn k
    have hh : d ≤ min (2^n) (k * multiplicity (combine f g)) := le_min hd (by simpa using hm)
    have hl := h m (by simpa using hk) xs
    exact he.not_ge (le_trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)).trans hx)
      (by positivity)) hl)
  | succ r ih =>
    intro v
    rw [diff_combine]
    by_contra hn
    have ht : ¬ Low r (Noise.diff (combine f g) v) := by rwa [diff_combine]
    apply hn
    apply ih (h.diff (k := 2^r*k) (by rw [pow_succ]; exact le_of_eq (by ring)) v) (hg v)
    rw [← diff_combine]
    apply hm.trans
    apply le_trans _ (Nat.mul_le_mul_left _ (multiplicity_diff ht))
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem EvenClose.low (h : EvenClose f g (2^r*k) ε) (hg : Low (r+2) g)
    (hd : d ≤ 2^n) (hm : d ≤ 2^(r+1) * k * multiplicity (combine f g))
    (he : ε < 2 * (d:ℝ) / 2^n) : Low (r+1) (combine f g) := by
  intro v
  rw [diff_combine]
  by_contra hn
  have ht : ¬ Low r (Noise.diff (combine f g) v) := by rwa [diff_combine]
  apply hn
  apply (h.diff v).low (hg v) hd _ he
  rw [← diff_combine]
  apply hm.trans
  apply le_trans _ (Nat.mul_le_mul_left _ (multiplicity_diff ht))
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem EvenClose.top (h : EvenClose f g (2^r*k) ε) (hg : Low (r+2) g)
    (hd : 2 * (2^r*k) ≤ 2^n) (he : ε < 4 * ((2^r*k:ℕ):ℝ) / 2^n) :
    Low (r+1) (combine f g) := by
  apply h.low hg hd
  · rw [pow_succ]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (multiplicity_pos _))
    exact le_of_eq (by ring)
  push_cast
  push_cast at he
  exact he.trans_eq (by ring)

theorem point_weight (n : ℕ) : weight (originPoint n) = 1 := by
  have he : (univ.filter fun x => originPoint n x = true) = {fun _ : Fin n => false} := by
    ext x
    simp [originPoint]
  rw [weight,he,card_singleton]

theorem point_degree (hr : r < n) : ¬ Low (r+1) (originPoint n) := by
  intro h
  have hh := h.zero_of_light (by rw [point_weight,mul_one]; exact Nat.pow_lt_pow_right (by decide) hr)
  simpa [originPoint] using hh (fun _ => false)

theorem flip_top (g : BooleanFunction n) (hr : r < n) :
    ∃ f, edits f g = 1 ∧ ¬ Low (r+1) (combine f g) := by
  let f := combine (originPoint n) g
  have he : combine f g = originPoint n := by funext; simp [f,combine]
  exact ⟨f,by rw [← weight_combine,he,point_weight],by rw [he];exact point_degree hr⟩

theorem even_top_iff (hg : Low (r+2) g) (hr : r < n) (hd : 2 * (2^r*k) ≤ 2^n) :
    (∀ f, EvenClose f g (2^r*k) ε → Low (r+1) (combine f g)) ↔
      ε < 4 * ((2^r*k:ℕ):ℝ) / 2^n := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨f,hf,hn⟩ := flip_top g hr
    apply hn (h f ?_)
    intro xs
    exact (even_edits f g _ xs).trans (by simpa [hf] using he)
  exact fun he _ h => h.top hg hd he

theorem tv_top_iff (hg : Low (r+2) g) (hr : r < n) (hd : 2 * (2^r*k) ≤ 2^n) :
    (∀ f, TVClose f g (2 * (2^r*k)) ε → Low (r+1) (combine f g)) ↔
      ε < 2 * ((2^r*k:ℕ):ℝ) / 2^n := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨f,hf,hn⟩ := flip_top g hr
    apply hn (h f ?_)
    intro S hs
    exact (tv_edits f g _ S hs).trans (by simpa [hf] using he)
  intro he _ h
  apply EvenClose.top (h.entries _ le_rfl) hg hd
  exact (mul_lt_mul_of_pos_left he (by norm_num : (0:ℝ) < 2)).trans_eq (by ring)

end Noise

end QGCT.Masking
