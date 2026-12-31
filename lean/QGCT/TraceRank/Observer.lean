module

public import QGCT.TraceRank.Verifier

/-!
# Explicit finite and asymptotic bounds for affine Euler observers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PowerSeries
attribute [local instance high] labelDec
variable {m : ℕ} {T : Finset (Finset (Label m))} {c : Finset (Label m) → ℂ} {b : ℂ}

/-- A probe may use its own base field size. -/
def EulerRule (m : ℕ) (T : Finset (Finset (Label m))) (q : Finset (Label m) → ℕ)
    (c : Finset (Label m) → ℂ) (b : ℂ) : Prop :=
  ∀ x : BitString (m*m+m*m),
    b + ∑ S ∈ T, c S * coeff 1 (series (q S) ⊥ (instanceTable x) S) =
      if distinct x then 1 else 0

theorem EulerRule.bound {q : Finset (Label m) → ℕ} (h : EulerRule m T q c b) :
    2^(m*m) ≤ 1 + T.card * ((m * 2^m)*4) := by
  apply exponential (m := m) (b := b) (c := fun S => c S * (q S : ℂ))
  intro x
  simpa only [coefficient,mul_assoc] using h x

theorem exponential_floor (hm : 5 ≤ m) {t : ℕ}
    (h : 2^(m*m) ≤ 1 + t * ((m * 2^m)*4)) :
    2^(m*m - 2*m) < t := by
  have hg : 4*m + 2 ≤ 2^m := by
    clear h
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hk : 2*m ≤ m*m := Nat.mul_le_mul_right _ (by omega)
  have hz : 1 < 2^m := by omega
  by_contra! ht
  have le := h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  have W : 2^(m*m - 2*m) * ((m * 2^m)*4) + 2 ≤ 2^(m*m) := by
    calc
      _ ≤ 2^(m*m - 2*m) * ((m * 2^m)*4) + 2^(m*m - 2*m) * (2 * 2^m) :=
        Nat.add_le_add_left (by have : 0 < 2^(m*m-2*m) := by positivity
                                nlinarith) _
      _ = 2^(m*m - 2*m) * ((4*m+2)*2^m) := by ring
      _ ≤ 2^(m*m - 2*m) * (2^m*2^m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)
      _ = _ := by rw [← pow_add,← pow_add,← two_mul,Nat.sub_add_cancel hk]
  omega

theorem separation_euler (m : ℕ) (hm : 5 ≤ m) :
    (∀ x : BitString (m*m+m*m),
      (∃ w : BitString (m+m), checker (Fin.append x w) = true) ↔ distinct x = true) ∧
    complexity interpretation (single (checker (m := m))) ≤ m * (14*m + 9) + 1 ∧
    complexity interpretation (single (distinct (n := m*m))) ≤ m*m*5+1 ∧
    ∀ T q c b, EulerRule m T q c b → 2^(m*m-2*m) < T.card :=
  ⟨check_language,checker_cost m,easy _,fun _ _ _ _ h => exponential_floor hm h.bound⟩

set_option exponentiation.threshold 512 in
theorem twenty :
    complexity interpretation (single (checker (m := 20))) ≤ 5781 ∧
    complexity interpretation (single (distinct (n := 400))) ≤ 2001 ∧
    ∀ T q c b, EulerRule 20 T q c b → 2^373 < T.card := by
  refine ⟨checker_cost 20, easy 400, ?_⟩
  intro T q c b h
  have hh := h.bound
  norm_num at hh ⊢
  omega
end QGCT.TraceRank
