module

public import QGCT.Routing.Transfer

/-!
# Arithmetic of families with polynomial address length
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

def EncodableSize (f : ℕ → ℕ) := ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧ ∀ n, f n ≤ 2^(b n)

namespace EncodableSize

variable {f g : ℕ → ℕ}

theorem power (h : PolynomiallyBounded f) :
    EncodableSize (fun n => 2^f n) := ⟨f,h,fun _ => le_rfl⟩

theorem mono (hg : EncodableSize g) (h : ∀ n, f n ≤ g n) : EncodableSize f := by
  obtain ⟨b,hb,he⟩ := hg
  exact ⟨b,hb,fun n => (h n).trans (he n)⟩

theorem of_poly (h : PolynomiallyBounded f) : EncodableSize f :=
  (power h).mono (fun _ => Nat.lt_two_pow_self.le)

theorem fixed (c : ℕ) : EncodableSize (fun _ => c) :=
  of_poly (PolynomiallyBounded.const c)

theorem mul (hf : EncodableSize f) (hg : EncodableSize g) :
    EncodableSize (fun n => f n*g n) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  refine ⟨_,ha.add hb,fun n => ?_⟩
  dsimp only
  rw [pow_add]
  exact Nat.mul_le_mul (h n) (k n)

theorem add (hf : EncodableSize f) (hg : EncodableSize g) :
    EncodableSize (fun n => f n+g n) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  refine ⟨_,(ha.add hb).add (PolynomiallyBounded.const 1),fun n => ?_⟩
  dsimp only
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add
    ((h n).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    ((k n).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem bits (h : EncodableSize f) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n)) := by
  obtain ⟨a,ha,he⟩ := h
  exact ha.mono_of_le fun n => Nat.clog_le_of_le_pow (he n)

end EncodableSize
end QGCT.Routing
