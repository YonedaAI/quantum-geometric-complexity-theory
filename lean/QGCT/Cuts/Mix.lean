module

public import QGCT.Cuts.Rare

/-!
# A single budget for all six probe distributions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

theorem sparse_bound {C : ℝ} (hC : Gain C) (r : Row n) (hr : r.points ⊆ R)
    (hb : B ⊆ R \ H) (hd : D ∈ axes (R \ H) x)
    (hn : ¬ Rich (R \ H) x (axes (R \ H) x)) :
    ((R \ H).card:ℝ)^3 * jump (amount r H) B D ≤
      C * 2^(R.card + (R \ H).card) * linearSeen r H := by
  let P (a : (affine n).words) := Match R a.val (probe (R \ H) x D)
  let Q (b : BooleanFunction n) := Match (R \ H) b (flag B)
  let j := jump (amount r H) B D
  let p := (draw (affine n)).prob P
  let q := (coin (BitString n)).prob Q
  have hh : j * p * q ≤ linearSeen r H := by
    refine Law.lower _ (P := Q) (fun _ => Law.nonneg _ (fun _ => change_pos _ _ _ _)) ?_
    intro b h
    exact Law.lower _ (P := P) (fun _ => change_pos _ _ _ _)
      (fun _ he => hit r H hr hb hd (outside_match hb h) he)
  have hl : ((R \ H).card:ℝ)^3 ≤ C * 2^R.card * p :=
    thin_trace hC sdiff_subset hn _ (probe_mem hd)
  have hq : 1 = 2^(R \ H).card * q := fair_match _ _
  refine (mul_le_mul_of_nonneg_right hl (jump_nonneg _ _ _)).trans ?_
  calc
    _ = C * 2^(R.card + (R \ H).card) * (j * p * q) := by
      rw [pow_add]
      change C * 2^R.card * p * j = _
      nth_rw 1 [← mul_one (C * 2^R.card * p * j),hq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (mul_nonneg hC.pos.le (by positivity))

def energy (r : Row n) (H : Finset (BitString n)) :=
  seen r H fair + linearSeen r H + ∑ c : Cell, seen r H (tilt c)

theorem energy_pos (r : Row n) (H : Finset (BitString n)) : 0 ≤ energy r H :=
  add_nonneg (add_nonneg (seen_pos _ _ _) (linear_pos _ _))
    (sum_nonneg fun _ _ => seen_pos _ _ _)

theorem energy_budget {I : Type*} [Fintype I] (p : Model n I) (H : Finset (BitString n)) :
    ∑ i, energy (p.row i) H ≤ 18 := by
  have ht : ∑ i, ∑ c : Cell, seen (p.row i) H (tilt c) ≤ 12 := by
    rw [sum_comm]
    refine (sum_le_sum (fun c _ => seen_budget p H (tilt c))).trans ?_
    norm_num [Cell]
  simp only [energy,sum_add_distrib]
  linarith [seen_budget p H fair,linear_budget p H]

end QGCT.Cuts
