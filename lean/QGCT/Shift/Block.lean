module

public import QGCT.Shift.Gap

/-!
# A constant-degree spectral comparison without a target decider

In an active block the address supplies a proposed positive witness
for the first input. The verifier on the second input is used only
as the marking predicate. All unwanted energies are at least two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Shift

open Matrix
open scoped ComplexOrder

variable {m : ℕ}

def dilation (m : ℕ) : ℝ := 14 * 2^m

theorem dilation_pos (m : ℕ) : 0 < dilation m := by unfold dilation; positivity

def block (b : Bool) (f : Cell m → Bool) (a : ℝ) : Matrix (Cell m) (Cell m) ℂ :=
  if b then (a:ℂ) • (1 : Matrix (Cell m) (Cell m) ℂ) + (dilation m : ℂ) • H f
  else (2:ℂ) • 1

def value {X : Type} [Fintype X] (B : Matrix X X ℂ) (l : ℝ) :=
  ∃ v : X → ℂ, v ≠ 0 ∧ B *ᵥ v = (l:ℂ) • v

theorem action (f : Cell m → Bool) (a : ℝ) (v : Cell m → ℂ) :
    block true f a *ᵥ v = (a:ℂ) • v + (dilation m:ℂ) • (H f *ᵥ v) := by
  rw [block,ite_eq_left rfl,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec]

theorem hermitian (b : Bool) (f : Cell m → Bool) (a : ℝ) :
    (block b f a).IsHermitian := by
  change (block b f a)ᴴ = _
  cases b <;> simp [block,(positive f).isHermitian.eq]

variable {b : Bool} {f : Cell m → Bool} {a l : ℝ} {v : Cell m → ℂ}

theorem recover (h : block true f a *ᵥ v = (l:ℂ) • v) :
    H f *ᵥ v = (((l-a)/dilation m:ℝ):ℂ) • v := by
  rw [action] at h
  have hn : (dilation m:ℂ) ≠ 0 := by exact_mod_cast (dilation_pos m).ne'
  apply_fun (fun z : Cell m → ℂ => (dilation m:ℂ) • z)
  · simp only [smul_smul,Complex.ofReal_div,Complex.ofReal_sub,mul_div_cancel₀ _ hn,sub_smul]
    exact eq_sub_of_add_eq' h
  exact smul_right_injective _ hn

theorem isolated (ha : 0 ≤ a) (hl : l < 2) (hv : v ≠ 0)
    (h : block b f a *ᵥ v = (l:ℂ) • v) :
    b = true ∧ (∀ x, f x = false) ∧ l = a ∧ ∀ x y, v y = v x := by
  cases b
  · rw [block,ite_eq_right (by decide),smul_mulVec,one_mulVec] at h
    have ht : (2:ℂ) = l := smul_left_injective _ hv h
    exact (hl.ne (by exact_mod_cast ht.symm)).elim
  have he : 7 * 2^m * ((l-a) / dilation m) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (dilation_pos _),one_mul,dilation]
    have h₂ := mul_lt_mul_of_pos_left (show l-a < 2 by linarith) (show (0:ℝ) < 7 * 2^m by positivity)
    linarith
  obtain ⟨hf,hz,hd⟩ := small he hv (recover h)
  exact ⟨rfl,hf,sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
    (dilation_pos m).ne'),hd⟩

theorem low (ha : 0 ≤ a) (hl : l < 2) :
    value (block b f a) l ↔ b = true ∧ (∀ x, f x = false) ∧ l = a := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨hb,hf,he,_⟩ := isolated ha hl hv h
    exact ⟨hb,hf,he⟩
  rintro ⟨rfl,hf,rfl⟩
  refine ⟨fun _ => 1,?_,?_⟩
  · intro h
    exact one_ne_zero (congrFun h (fun _ => false))
  rw [action,unmarked hf,smul_zero,add_zero]

end QGCT.Shift
