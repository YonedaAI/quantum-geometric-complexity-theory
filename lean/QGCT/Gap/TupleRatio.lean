module

public import QGCT.Gap.TupleFresh

/-!
# A uniform multiplicative comparison

The loss factor in ordinary cost divided by exchange cost is
at most 6 + 8/c + 2/c². All batch sizes are compared on the
same scalar truth table. There is no upper restriction on d.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {c t : ℕ} {v : Table n d} {f : BooleanFunction m}

def factor (c : ℕ) := 2*(c+1)*(3*c+1)

structure Ratio (c : ℕ) (v : Table n d) (f : BooleanFunction m) : Prop where
  price : (c:ℝ)^2 * poolCost (Set.range v) * maximumPrice {f} ≤
    factor c * (gates f:ℝ) * maximumPrice (Set.range v)
  batch (N : ℕ) : c^2 * poolCost (Set.range v) * batchCost {f} N ≤
    factor c * gates f * batchCost (Set.range v) N

theorem ratio_large (h : Typical c f) (hv : Presents v f) (hf : Fresh v)
    (hb : Budget d t) (ht : c*t ≤ (2*c+1)*2^d) : Ratio c v f := by
  obtain ⟨hp,hq⟩ := hf.scaled hv hb ht
  have hc := h.twice hv.1 v
  constructor
  · have hc' : (c:ℝ)*poolCost (Set.range v) ≤ 2*(c+1:ℝ)*gates f := by exact_mod_cast hc
    have hu := mul_le_mul hc' hp (mul_nonneg (Nat.cast_nonneg c)
      (by obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained {f}; rw [← hp]; positivity))
      (by positivity)
    unfold factor
    push_cast
    linarith only [hu]
  intro N
  unfold factor
  linarith only [Nat.mul_le_mul hc (hq N)]

theorem ratio_small (h : Typical c f) (hv : Presents v f) (hf : Fresh v)
    (hc : 0 < c) (hd : c*d ≤ n) : Ratio c v f := by
  obtain ⟨hp,hq⟩ := hf.uniform hv
  have hu := h.near hv.1 hd v
  have hv' : c^2 * poolCost (Set.range v) * 4 ≤ factor c * gates f := by
    apply (Nat.mul_le_mul_right 4 hu).trans
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    unfold factor
    nlinarith
  constructor
  · have hl : (c:ℝ)^2 * poolCost (Set.range v) * 4 ≤ (factor c:ℝ) * gates f := by
      exact_mod_cast hv'
    have hn : 0 ≤ maximumPrice (Set.range v) := le_trans (by positivity) hf.price
    linarith only [mul_le_mul_of_nonneg_right hl hn,
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (c:ℝ)^2 * poolCost (Set.range v))]
  intro N
  linarith only [Nat.mul_le_mul_right (batchCost (Set.range v) N) hv',
    Nat.mul_le_mul_left (c^2 * poolCost (Set.range v)) (hq N)]

theorem ratio (hc : 0 < c) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ f : BooleanFunction m, Typical c f →
      ∀ {n d : ℕ} (v : Table n d), Presents v f → Fresh v → Ratio c v f := by
  obtain ⟨d₀,h⟩ := fast hc
  filter_upwards [Filter.eventually_ge_atTop ((c+1)*d₀)] with m hm
  intro f ht n d v hv hf
  rcases le_or_gt d₀ d with hd|hd
  · obtain ⟨_,hb,hu⟩ := h d hd
    exact ratio_large ht hv hf hb hu
  apply ratio_small ht hv hf hc
  have hh := (Nat.mul_le_mul_left (c+1) hd.le).trans hm
  have := hv.1
  rw [add_mul,one_mul] at hh
  omega

end QGCT.Gap.Tuple
