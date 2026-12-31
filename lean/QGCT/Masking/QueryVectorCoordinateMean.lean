module

public import QGCT.Masking.QueryVectorPairMean

/-!
# Eliminating one coordinate in a family of nonnegative functions
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
namespace Fiber

open Real

variable {I J : Type*}

variable [Fintype I] [DecidableEq I]

local notation "Ω" => (I → Bool)

def avg (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω

theorem avg_const (c : ℝ) : avg (fun _ : Ω => c) = c := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

theorem avg_nonneg {f : Ω → ℝ} (hf : ∀ x, 0≤f x) : 0≤avg f :=
  div_nonneg (sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x≤g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

def mix (i : I) (f : Ω → ℝ) (x : Ω) :=
  (f (Function.update x i true) + f (Function.update x i false))/2

def smooth (i : I) (f : Ω → ℝ) (x : Ω) :=
  rms (f (Function.update x i true)) (f (Function.update x i false))

theorem avg_mix (i : I) (f : Ω → ℝ) : avg (mix i f) = avg f := by
  let e : Equiv.Perm (Ω × Bool) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 i p.2,p.1 i)) (by
      rintro ⟨u,x⟩
      simp)
  have he := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  change (∑ x, (f (Function.update x i true) + f (Function.update x i false))) =
    ∑ x, (f x + f x) at he
  rw [avg,avg]
  unfold mix
  rw [← sum_div,he,sum_add_distrib,add_self_div_two]

theorem avg_smooth (i : I) (f : Ω → ℝ) :
    avg (fun x => smooth i f x ^ 2) = avg (fun x => f x ^ 2) := by
  simp only [smooth,rms_sq]
  exact avg_mix i (fun x => f x ^ 2)

omit [Fintype I] in
def Localized (S : Finset I) (f : Ω → ℝ) :=
  ∀ x y, (∀ i∈S, x i = y i) → f x = f y

omit [Fintype I] in
theorem Localized.smooth {S : Finset I} {f : Ω → ℝ} (h : Localized S f) (i : I) :
    Localized (S.erase i) (Fiber.smooth i f) := by
  intro x y he
  have ht (b : Bool) : f (Function.update x i b) = f (Function.update y i b) := by
    apply h
    intro j hj
    by_cases hu : j=i
    · subst j;simp
    simpa [hu] using he j (mem_erase.mpr ⟨hu,hj⟩)
  rw [Fiber.smooth,Fiber.smooth,ht,ht]

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
