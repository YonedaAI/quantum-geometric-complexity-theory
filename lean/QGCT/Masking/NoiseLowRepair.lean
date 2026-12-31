module

public import QGCT.Masking.NoiseTop

/-!
# Recovering the top Boolean layer up to a small exceptional set

Every group of 2^r paired slots tests a first difference of an
(r−1)-fold difference. The reference test is constant. Averaging
repeated tests and correcting the approximate cocycle gives a
lower-degree difference outside the stated exceptional set.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n k r q : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem affine_failure (hg : Low 2 g) (v : BitString n) :
    ∃ b, Symmetry g v b ∧ ∀ f, weight (diff (combine f g) v) = failures f v b := by
  let b := diff g v (origin n)
  have hc (x) : diff g v x = b := (show Low 1 (diff g v) from hg v).constant x
  have hx (u w t : Bool) : (u ^^ w) = t → w = (u ^^ t) := by decide +revert
  refine ⟨b,fun x => hx _ _ _ (hc x),fun f => ?_⟩
  rw [diff_combine,weight_combine]
  unfold edits failures
  congr 1
  ext x
  rw [mem_filter,mem_filter,hc]
  have he (u w t : Bool) : (u ^^ w) ≠ t ↔ w ≠ (u ^^ t) := by decide +revert
  exact and_congr_right fun _ => he _ _ _

theorem EvenClose.rare (h : EvenClose f g (2^r*k) ε) (hg : Low (r+2) g)
    (hk : 0 < k) (he : ε ≤ 1/2) (hq : ε * 2^n ≤ (k:ℝ)*q) :
    Rare q (r+1) (combine f g) := by
  induction r generalizing f g with
  | zero =>
    rw [pow_zero,one_mul] at h
    intro v
    obtain ⟨b,hb,hu⟩ := affine_failure hg v
    change weight (Noise.diff (combine f g) v) ≤ q
    rw [hu]
    exact Nat.cast_le (α := ℝ) |>.mp
      (le_of_mul_le_mul_left ((h.failures_le hb hk he).trans hq) (by positivity))
  | succ r ih =>
    intro v
    rw [diff_combine]
    exact ih ((h.diff v) _ (by rw [pow_succ]; exact le_of_eq (by ring))) (hg v)

theorem combine_distance (f g p : BooleanFunction n) :
    weight (combine (combine f g) p) = edits f (combine g p) := by
  have he : combine (combine f g) p = combine f (combine g p) := by
    funext x
    simp [combine]
  rw [he,weight_combine]

theorem EvenClose.correct (h : EvenClose f g (2^r*k) ε) (hg : Low (r+2) g)
    (hk : 0 < k) (he : ε ≤ 1/2) (hq : ε * 2^n ≤ (k:ℝ)*q)
    (hs : 0 < r → 2^(r-1) * (3*q) < 2^n) :
    ∃ p, Low (r+1) p ∧ edits f (combine g p) ≤ q := by
  obtain ⟨p,hp,hd⟩ := (h.rare hg hk he hq).correct (fun hr => by
    simpa only [show r+1-2 = r-1 by omega] using hs (by omega))
  exact ⟨p,hp,by rwa [combine_distance] at hd⟩

theorem correction_unique {u v : BooleanFunction n} (hu : Low (r+1) u) (hv : Low (r+1) v)
    (he : edits f (combine g u) ≤ q) (he' : edits f (combine g v) ≤ q)
    (hs : 2^r * (2*q) < 2^n) : u = v := by
  have hh : weight (combine u v) ≤ 2*q := by
    rw [← combine_distance] at he he'
    have heq : combine u v = combine (combine (combine f g) u) (combine (combine f g) v) := by
      have hx (a b c : Bool) : (b ^^ c) = ((a ^^ b) ^^ (a ^^ c)) := by decide +revert
      exact funext fun _ => hx _ _ _
    rw [heq,two_mul]
    exact (weight_add _ _).trans (Nat.add_le_add he he')
  have hz := (hu.add hv).zero_of_light ((Nat.mul_le_mul_left _ hh).trans_lt hs)
  have hx (x y : Bool) : (x ^^ y) = false → x = y := by decide +revert
  exact funext fun x => hx _ _ (hz x)

theorem Rare.unique (h : Rare q (r+1) (combine f g))
    (hs : 2^r * (2*q) < 2^n) :
    ∃! p, Low (r+1) p ∧ edits f (combine g p) ≤ q := by
  have ht : 0 < r → 2^(r-1) * (3*q) < 2^n := by
    intro hr
    apply lt_of_le_of_lt _ hs
    conv_rhs => rw [← Nat.sub_add_cancel hr,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p,hp,hd⟩ := h.correct (fun hr => by
    simpa only [show r+1-2 = r-1 by omega] using ht (by omega))
  rw [combine_distance] at hd
  exact ⟨p,⟨hp,hd⟩,fun _ hv => correction_unique hv.1 hp hv.2 hd hs⟩

theorem EvenClose.unique (h : EvenClose f g (2^r*k) ε) (hg : Low (r+2) g)
    (hk : 0 < k) (he : ε ≤ 1/2) (hq : ε * 2^n ≤ (k:ℝ)*q)
    (hs : 2^r * (2*q) < 2^n) :
    ∃! p, Low (r+1) p ∧ edits f (combine g p) ≤ q :=
  (h.rare hg hk he hq).unique hs

end Noise

end QGCT.Masking
