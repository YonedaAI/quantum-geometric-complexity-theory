module

public import QGCT.Cuts.Cover

/-!
# Averaging the complete update with a common background
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def refill (i : ℕ) (r : Row n) (H : Finset (BitString n)) :=
  (coin (BitString n)).mean fun b =>
    (samples n i).mean (increase r H (outside H b))

theorem refill_pos (i : ℕ) (r : Row n) (H : Finset (BitString n)) :
    0 ≤ refill i r H :=
  Law.nonneg _ fun _ => Law.nonneg _ fun _ => increase_pos _ _ _ _

theorem refill_budget {I : Type*} [Fintype I] (p : Model n I)
    (i : ℕ) (H : Finset (BitString n)) :
    ∑ j, refill i (p.row j) H ≤ (tries i:ℝ) := by
  let f j b := increase (p.row j) H (outside H b) (i := i)
  unfold refill
  rw [← Law.sum _ univ (fun j b => (samples n i).mean (f j b))]
  apply Law.le_const
  intro b
  rw [← Law.sum _ univ (fun j => f j b)]
  exact Law.le_const _ fun _ => increase_budget p H _ _

theorem refill_bound {i : ℕ} {r : Row n} (hr : r.points ⊆ R) (hx : x ∈ R \ H)
    (hi : (R ∩ H).card = i) :
    delta r R H x ≤ (2:ℝ)^((R \ H).card+1) * refill i r H := by
  let P := fun b => Match (R \ H) b (flag {x})
  let μ := coin (BitString n)
  have hu : delta r R H x * (1/2) * μ.prob P ≤ refill i r H := by
    refine Law.lower _ (fun _ => Law.nonneg _ fun _ => increase_pos _ _ _ _) ?_
    intro b h
    have hb := outside_match (singleton_subset_iff.mpr hx) h
    exact (mul_le_mul_of_nonneg_left (complete_rate (R ∩ H) hi) (delta_pos hr hx)).trans
      (Law.lower _ (fun _ => increase_pos _ _ _ _) (fun _ => delta_le hr hb))
  have he : 1 = 2^(R \ H).card * μ.prob P := fair_match _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^((R \ H).card+1)))
  rw [pow_succ]
  apply le_of_eq
  calc
    _ = delta r R H x * (2^(R \ H).card * μ.prob P) := by rw [← he,mul_one]
    _ = _ := by ring

def costStep (C : ℝ) (k i t : ℕ) (r : Row n) (H : Finset (BitString n)) :=
  (t:ℝ)^2 * (entry r H + 2^(t+1) * refill i r H) +
    100 * (C * 2^(k+t) * energy r H)

def step (r : Row n) (A : Finset (BitString n)) (x : BitString n) :=
  r.value (ground (insert x A)) - r.value (ground A)

theorem local_step {C : ℝ} {i t : ℕ} (hC : Gain C) {r : Row n}
    (hr : r.points ⊆ R) (hx : x ∈ R \ H)
    (hk : R.card = k) (hi : (R ∩ H).card = i) (ht : (R \ H).card = t) :
    (t:ℝ)^2 * step r (R ∩ H) x ≤ costStep C k i t r H := by
  subst k t
  have ha := singleton hC hr hx
  have hb := mul_le_mul_of_nonneg_left (refill_bound hr hx hi)
    (sq_nonneg ((R \ H).card:ℝ))
  rw [costStep,step,← restrict_ground r hr,← entry_eq r hr H]
  unfold delta at hb
  linarith only [ha,hb]

end QGCT.Cuts
