module

public import QGCT.Masking.ProbePath

/-!
# A sparse difference of row distributions cannot vanish on the grid

For a path isolating one row, take the product of centered second
differences along the signed edges. Every other row has a zero step.
The surviving contribution is its nonzero coefficient times a strictly
positive integer, regardless of the starting weights.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Positions.Stencil

variable {X : Type*} [Fintype X] [DecidableEq X] {d t : ℕ}

def dot (b : X → ℤ) (s : X → Bool) : ℤ := ∑ x, b x * zs (s x)

def evaluate (t : ℕ) (S : Finset (X → Bool)) (c : (X → Bool) → ℤ) (b : X → ℤ) : ℤ :=
  ∑ s ∈ S, c s * power t (dot b s)

theorem perturb_dot (z : Fin (d+1) ↪ X) (r s : X → Bool) (i : Fin d) :
    dot (perturb z r i) s = step z r s i := by
  simp [dot,perturb,add_mul,sum_add_distrib,ite_mul,step]

theorem adjust_dot (z : Fin (d+1) ↪ X) (r s : X → Bool)
    (σ : Fin d → Fin 3) (b : X → ℤ) :
    dot (b + adjust z r σ) s = dot b s + offset (step z r s) σ := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib,adjust,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← perturb_dot z r s i,dot,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem contraction (z : Fin (d+1) ↪ X) (r : X → Bool) (b : X → ℤ)
    (S : Finset (X → Bool)) (c : (X → Bool) → ℤ) (t : ℕ) :
    ∑ σ, coefficient σ * evaluate t S c (b + adjust z r σ) =
      ∑ s ∈ S, c s * apply (step z r s) (power t) (dot b s) := by
  simp only [evaluate,adjust_dot,apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem detect (z : Fin (d+1) ↪ X) (r : X → Bool) (b : X → ℤ)
    (S : Finset (X → Bool)) (c : (X → Bool) → ℤ)
    (hd : 0 < d) (ht : d ≤ t) (hr : r ∈ S) (hc : c r ≠ 0)
    (hi : ∀ s ∈ S, s ≠ r → ∃ i, step z r s i = 0) :
    ∃ σ, evaluate t S c (b + adjust z r σ) ≠ 0 := by
  by_contra! he
  have hh := contraction z r b S c t
  simp only [he,mul_zero,sum_const_zero] at hh
  rw [sum_eq_single_of_mem r hr (fun s hs hn => by
    rw [of_zero_step _ (hi s hs hn),mul_zero]),step_self] at hh
  exact (mul_ne_zero hc (result_pos (Or.inl hd) ht (dot b r)).ne') hh.symm

def vertices (z : Fin (d+1) ↪ X) := univ.image z

omit [Fintype X] in
theorem vertices_card (z : Fin (d+1) ↪ X) : (vertices z).card = d+1 := by
  simp [vertices,card_image_of_injective _ z.injective]

omit [Fintype X] in
theorem adjust_off (z : Fin (d+1) ↪ X) (r : X → Bool) (σ : Fin d → Fin 3)
    {x : X} (hx : x ∉ vertices z) : adjust z r σ x = 0 := by
  have hn (i) : z i ≠ x := fun h => hx (mem_image.mpr ⟨i,mem_univ _,h⟩)
  simp [adjust,perturb,hn]

end Positions.Stencil

end QGCT.Masking
