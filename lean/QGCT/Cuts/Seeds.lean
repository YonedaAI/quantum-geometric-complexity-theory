module

public import QGCT.Cuts.Bias

/-!
# Sampling two Boolean functions with a prescribed background
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

variable [Fintype X] {R H : Finset X}

def drawPair (H : Finset X) (ν : Law Cell) : Law (X → Cell) :=
  Law.independent fun y => if y ∈ H then fixed else ν

theorem pair_probability (H R : Finset X) (ν : Law Cell)
    (p : X → Cell) (hp : ∀ y ∈ H, (p y).1 = false) :
    2^(R ∩ H).card * (drawPair H ν).prob (fun a => ∀ y ∈ R, a y = p y) =
      ∏ y ∈ R \ H, ν.wt (p y) := by
  rw [drawPair,Law.cylinder]
  have hh : ∏ y ∈ R, (if y ∈ H then fixed else ν).wt (p y) =
      (∏ y ∈ R \ H, ν.wt (p y)) * (1/2:ℝ)^(R ∩ H).card := by
    rw [← prod_sdiff (show R ∩ H ⊆ R from inter_subset_left),
      show R \ (R ∩ H) = R \ H by ext; simp,
      ← prod_const]
    congr 1
    · exact prod_congr rfl fun y hy => by rw [ite_eq_right (mem_sdiff.mp hy).2]
    apply prod_congr rfl
    intro y hy
    have he := (mem_inter.mp hy).2
    simp only [ite_eq_left he,fixed,hp y he,Bool.false_eq_true,↓reduceIte]
  rw [hh,mul_left_comm,one_div,inv_pow,mul_inv_cancel₀ (by positivity),mul_one]

theorem coverage (H R : Finset X) (ν : Law Cell) (p : X → Cell)
    (hp : ∀ y ∈ H, (p y).1 = false) :
    2^(R.card + (R \ H).card) * (drawPair H ν).prob (fun a => ∀ y ∈ R, a y = p y) =
      4^(R \ H).card * ∏ y ∈ R \ H, ν.wt (p y) := by
  have he : R.card + (R \ H).card = 2*(R \ H).card + (R ∩ H).card := by
    have := card_sdiff_add_card_inter R H
    omega
  rw [he,pow_add,pow_mul,mul_assoc,pair_probability H R ν p hp]
  norm_num

theorem fair_coverage (H R : Finset X) (p : X → Cell)
    (hp : ∀ y ∈ H, (p y).1 = false) :
    1 = 2^(R.card + (R \ H).card) * (drawPair H fair).prob (fun a => ∀ y ∈ R, a y = p y) := by
  rw [coverage H R fair p hp,fair_prod]

theorem uneven_coverage {C : ℝ} (hC : Gain C) (H R : Finset X) (p : X → Cell)
    (hp : ∀ y ∈ H, (p y).1 = false) (hn : ¬ Balanced (R \ H) p) :
    ∃ c : Cell, ((R \ H).card:ℝ)^3 ≤ C * 2^(R.card + (R \ H).card) *
      (drawPair H (tilt c)).prob (fun a => ∀ y ∈ R, a y = p y) := by
  obtain ⟨c,hc⟩ := tilt_gain hC _ _ hn
  refine ⟨c,?_⟩
  rw [mul_assoc,coverage H R (tilt c) p hp]
  exact hc

end QGCT.Cuts
