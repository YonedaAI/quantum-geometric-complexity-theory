module

public import QGCT.Shift.Rows

/-!
# Optimal scaling up to a constant factor

The de Bruijn verifier uses a single marking bit per row, a
dimension-independent upper bound of nine and a uniform lower
bound of one over seven times the number of witnesses. For any
Hermitian construction, the number of possible marks times the
common gap is at most the query count times the upper energy bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder Classical

namespace QGCT.Shift.Rows

variable {X I : Type} [Fintype X] [Fintype I]

theorem scale {Z : Matrix X X ℂ} {A : I → Matrix X X ℂ}
    {ask : X → Finset I} {v : X → ℂ} {B δ : ℝ} {q : ℕ}
    (hZ : Z.PosSemidef) (ha : ∀ j, (A j).IsHermitian)
    (hv : v ≠ 0) (hz : Z *ᵥ v = 0) (hr : ∀ j x, j ∉ ask x → A j x = Z x)
    (hp : 0 < B) (hb : ∀ j w, expect (A j) w ≤ B * normSq w)
    (hl : ∀ j w, δ * normSq w ≤ expect (A j) w) (hq : ∀ x, (ask x).card ≤ q) :
    (Fintype.card I : ℝ) * δ ≤ q * B := by
  have h := budget ask v hZ ha hv hz hr (B := fun _ => B) (δ := fun _ => δ)
    (fun _ => hp) hb hl hq
  simpa only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp] using h

end QGCT.Shift.Rows

namespace QGCT.Shift

open Rows
variable {m : ℕ}

def markedAt (a : Cell m) (x : Cell m) := decide (x = a)

theorem single_row (a x : Cell m) (h : a ∉ ({x} : Finset (Cell m))) :
    H (markedAt a) x = H (fun _ => false) x := by
  have hx : x ≠ a := by simpa [eq_comm] using h
  funext y
  simp [H,penalty,Matrix.add_apply,diagonal_apply,markedAt,hx]

theorem tight (m : ℕ) :
    (∀ x : Cell m, ∀ a ∉ ({x} : Finset (Cell m)),
      H (markedAt a) x = H (fun _ => false) x) ∧
    (∀ a : Cell m, ∀ v, (1 / (7 * 2^m) : ℝ) * normSq v ≤ expect (H (markedAt a)) v ∧
        expect (H (markedAt a)) v ≤ 9 * normSq v) ∧
    (∀ δ : ℝ, (∀ a : Cell m, ∀ v, δ * normSq v ≤ expect (H (markedAt a)) v) →
        (2:ℝ)^m * δ ≤ 1) := by
  refine ⟨fun x a h => single_row a x h,fun a v => ?_,fun δ hd => ?_⟩
  · rw [Rows.expect,quadratic,Complex.ofReal_re]
    refine ⟨?_,bounded _ _⟩
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm _ (7*2^m)]
    exact marked (a := a) (by simp [markedAt]) v
  let a : Cell m := fun _ => false
  have h := hd a (fun _ => 1)
  rw [Rows.expect,quadratic,Complex.ofReal_re] at h
  simpa [form,energy,strain,loss,markedAt,normSq,size,mul_comm] using h

end QGCT.Shift
