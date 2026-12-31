module

public import QGCT.Refinement.Walk

/-!
# Detailed balance for finite walks without division by a frequency
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

variable {X Y : Type*} [Fintype X] (s : X → ℤ)
open Fintype (card_option card_fun)


def Balanced (T : Type*) [Fintype T] :=
  ∀ k : ℕ, freq s 1 ^ k * freqSum s T (-(k:ℤ)) =
    freq s (-1) ^ k * freqSum s T (k:ℤ)

theorem balanced_step (hs : Three s) (T : Type*) [Fintype T] (h : Balanced s T) :
    Balanced s (Option T) := by
  intro k
  cases k with
  | zero => simp
  | succ k =>
    rw [freqSum_option s hs, freqSum_option s hs]
    let a := freq s 1
    let b := freq s (-1)
    let z := freq s 0
    let r := freqSum s T
    rw [show -(↑(k+1):ℤ)-1 = -(↑(k+2):ℤ) by omega,
        show -(↑(k+1):ℤ)+1 = -(k:ℤ) by omega,
        show (↑(k+1):ℤ)-1 = (k:ℤ) by omega,
        show (↑(k+1):ℤ)+1 = (↑(k+2):ℤ) by omega]
    calc
      _ = a^(k+2)*r (-(↑(k+2):ℤ)) + a*b*(a^k*r (-(k:ℤ))) +
          z*(a^(k+1)*r (-(↑(k+1):ℤ))) := by dsimp [a,b,z,r]; ring
      _ = b^(k+2)*r (↑(k+2):ℤ) + a*b*(b^k*r (k:ℤ)) +
          z*(b^(k+1)*r (↑(k+1):ℤ)) := by
        rw [show a^(k+2)*r (-(↑(k+2):ℤ)) = b^(k+2)*r (↑(k+2):ℤ) from h (k+2),
            show a^k*r (-(k:ℤ)) = b^k*r (k:ℤ) from h k,
            show a^(k+1)*r (-(↑(k+1):ℤ)) = b^(k+1)*r (↑(k+1):ℤ) from h (k+1)]
      _ = _ := by dsimp [a,b,z,r]; ring

theorem balance (hs : Three s) (T : Type*) [Fintype T] : Balanced s T := by
  refine Fintype.induction_empty_option (P:=Balanced s) ?_ ?_ (balanced_step s hs) T
  · intro A B _ e h k
    let _ := Fintype.ofEquiv B e.symm
    rw [← freqSum_rename s e, ← freqSum_rename s e]
    exact h k
  · intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [freqSum_empty, freqSum_empty, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

omit [Fintype X] in
lemma balance_ineq {a b c d : ℕ} (h : a*c=b*d) : 2*(a*c+b*d) ≤ (a+b)*(c+d) := by
  have he : (a-b : ℤ)*(c-d : ℤ) ≤ 0 := by
    rcases lt_trichotomy a b with t|t|t
    · have hd : d ≤ c := by
        by_contra! h'
        have := Nat.mul_lt_mul_of_le_of_lt t.le h' (by omega)
        omega
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    · rw [t,sub_self,zero_mul]
    · have hc : c ≤ d := by
        by_contra! h'
        have := Nat.mul_lt_mul_of_le_of_lt t.le h' (by omega)
        omega
      exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have h' : (2:ℤ)*(a*c+b*d) ≤ (a+b:ℤ)*(c+d:ℤ) := by
    nlinarith only [he]
  exact_mod_cast h'
end QGCT.Refinement
