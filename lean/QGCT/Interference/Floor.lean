module

public import QGCT.Interference.Counter

/-!
# A uniform lower bound on every nonzero postselection probability
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

variable (D : Network α X) (s t : X)

def Width (b : ℕ) := ∀ g ∈ D, ∀ x, (block S g x).card ≤ b

theorem finite_width : Width S D (Fintype.card X) :=
  fun _ _ _ => Finset.card_le_univ _

theorem track_bound {b : ℕ} (hb : Width S D b) (ht : t ∈ reach S D {s}) :
    ((b:ℚ)⁻¹)^D.length ≤ transport (mean S) D t s := by
  induction D using List.reverseRecOn generalizing t with
  | nil =>
    have he : t = s := ht
    simp [he]
  | append_singleton D g ih =>
    rw [reach_append] at ht
    obtain ⟨y,hy,he⟩ := ht
    have hD : Width S D b := fun a ha => hb a (by simp [ha])
    have hg := hb g (by simp) t
    have hq : (b:ℚ)⁻¹ ≤ mean S g t y := by
      change g.tag S y = g.tag S t at he
      rw [mean,of_apply,ite_eq_left he]
      rw [←one_div,←one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast positive S g t)
        (by exact_mod_cast hg)
    rw [last,Matrix.mul_apply,List.length_append,List.length_singleton,pow_succ']
    exact (mul_le_mul hq (ih y hD hy) (by positivity) (nonneg S g t y)).trans
      (single_le_sum (f:=fun j => mean S g t j * transport (mean S) D j s)
        (fun j _ => mul_nonneg (nonneg S g t j) (transport_nonneg _ (nonneg S) D s j))
        (mem_univ y))

def post := ‖transport (shift S D.length) D (0,t) (0,s)‖^2

theorem post_eq :
    post S D s t = ((transport (mean S) D t s : ℚ) : ℝ)^2 := by
  rw [post,first_block S _ D s t le_rfl,rational_walk,
      ← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem post_zero : post S D s t = 0 ↔ t ∉ reach S D {s} := by
  rw [post_eq,←projected]
  simp

theorem post_bound {b : ℕ} (hb : Width S D b) (ht : t ∈ reach S D {s}) :
    ((b:ℝ)⁻¹)^(2*D.length) ≤ post S D s t := by
  rw [post_eq,Nat.mul_comm,pow_mul]
  have hh : (((((b:ℚ)⁻¹)^D.length:ℚ)):ℝ) ≤ ((transport (mean S) D t s : ℚ) : ℝ) :=
    Rat.cast_le.mpr (track_bound S D s t hb ht)
  push_cast at hh
  exact pow_le_pow_left₀ (by positivity) hh _

theorem post_total :
    ∑ y, ‖transport (shift S D.length) D y (0,s)‖^2 = 1 :=
  Return.normalized (dilation_unitary S _ D) _

theorem post_mem : post S D s t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  rw [←post_total S D s]
  exact single_le_sum (f:=fun y => ‖transport (shift S D.length) D y (0,s)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (0,t))
end QGCT.Interference
