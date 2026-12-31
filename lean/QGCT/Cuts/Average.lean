module

public import QGCT.Cuts.Incidence

/-!
# One common random background estimates a whole layer of changes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {i t : ℕ} {C : ℝ} {r : Row n}

def account (r : Row n) (A : Finset (BitString n)) := r.value (ground A)
def level (r : Row n) (R : Finset (BitString n)) (i : ℕ) := layer R i (account r)

theorem cost_pos (hC : Gain C) (k i t : ℕ) (r : Row n) (H : Finset (BitString n)) :
    0 ≤ costStep C k i t r H := by
  have hc := hC.pos
  have hd := entry_pos r H
  have he := refill_pos i r H
  have hf := energy_pos r H
  unfold costStep
  positivity

theorem cost_flux (hC : Gain C) (hr : r.points ⊆ R) (hk : R.card = k)
    (ht : k-i = t) (H : Finset (BitString n)) :
    (t:ℝ)^2 * (if (R ∩ H).card = i then flux R (account r) (R ∩ H) else 0)
      ≤ t * costStep C k i t r H := by
  split
  · rename_i hh
    have he : (R \ H).card = t := by
      have := card_sdiff_add_card_inter R H
      omega
    rw [flux,show R \ (R ∩ H) = R \ H by ext; simp,mul_sum]
    have hu := sum_le_sum (s := R \ H) fun x hx => local_step hC hr hx hk hh he
    rwa [sum_const,nsmul_eq_mul,he] at hu
  rw [mul_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (cost_pos hC _ _ _ _ _)

def bill (ν : Law Bool) (C : ℝ) (k i t : ℕ) (r : Row n) :=
  (coins (BitString n) ν).mean fun b => costStep C k i t r (randomSet b)

theorem mean_step (ν : Law Bool) (hC : Gain C) (hr : r.points ⊆ R) (hk : R.card = k)
    (hi : i < k) (ht : k-i = t) :
    binom (ν.wt true) k i * ((t:ℝ)^2 * (level r R (i+1) - level r R i)) ≤
      bill ν C k i t r := by
  let μ := coins (BitString n) ν
  let f := flux R (account r)
  let u (b : BooleanFunction n) := if (R ∩ randomSet b).card = i then f (R ∩ randomSet b) else 0
  let v (b : BooleanFunction n) := costStep C k i t r (randomSet b)
  have he : (t:ℝ)^2 * μ.mean u ≤ t * μ.mean v := by
    rw [← μ.scale,← μ.scale]
    exact μ.mono fun b => cost_flux hC hr hk ht _
  have hh : binom (ν.wt true) k i * ((t:ℝ) * (level r R (i+1) - level r R i)) = μ.mean u := by
    have hl := layer_sum ν (R := R) (i := i) (by omega) f
    unfold f at hl
    rw [flux_layer _ (by omega),hk,ht] at hl
    exact hl
  rw [← hh] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast (by omega : 0 < t))
  convert he using 1
  · ring
  rfl

end QGCT.Cuts
