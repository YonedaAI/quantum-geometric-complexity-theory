module

public import QGCT.Marked.Filters

/-!
# Every fixed rational mixture needs asymptotically two dimensions per step

We allow arbitrary finite periods. The error in the lower bound is
additive and depends only on the atoms and their weights.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {W : Type*} [Fintype W] [DecidableEq W] {r n L : ℕ} {U : Matrix W W ℂ}
  {v : W → ℂ} {m : ℕ → ℝ}

theorem Matches.propagates (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    {u : ℕ → ℚ} (hm : ∀ i, i ≤ L → m i = (u i : ℝ))
    {B : ℕ} (hb : ∀ i, i ≤ L → 2*i ≤ Fintype.card W → (u i).den ∣ B) :
    ∀ j, j ≤ L → (u j).den ∣ B := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_contra h
    apply h
    apply hb j hj
    refine hv.jump hn hu hj ⟨B,fun i hi => ?_,?_⟩
    · rw [hm i (by omega),Complex.ofReal_ratCast,clears]
      exact ih i hi (by omega)
    · rw [hm j hj,Complex.ofReal_ratCast,clears]
      exact h

def loss (x c : Fin r → ℚ) :=
  r-1 + Nat.clog (bank x) (charge x c * bank c)

theorem Matches.rational_lower (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    {x c : Fin r → ℚ} (hx : Function.Injective x) (hc : ∀ i, c i ≠ 0)
    (hb : 1 < bank x) (hm : ∀ i, i ≤ L → m i = (signal x c i : ℝ)) :
    2*L ≤ Fintype.card W + 2 * loss x c := by
  let D := Fintype.card W
  let K := charge x c * bank c
  have hk : 0 < K := Nat.mul_pos (bank_pos _) (bank_pos _)
  let s := D / 2
  let t := L - (r-1)
  have hs : ∀ j, j ≤ L → (signal x c j).den ∣ bank c * bank x ^ s :=
    hv.propagates hn hu hm (fun j _ hj => start_den x c (by unfold s D; omega))
  by_cases hL : r-1 ≤ L
  · have hd := end_den (t := t) (B := bank c * bank x ^ s) hx hc
      (fun j => hs (t+j.val) (by unfold t; omega))
    rw [← mul_assoc] at hd
    have ht : t ≤ Nat.clog (bank x) K + s := by
      apply (Nat.pow_le_pow_iff_right hb).mp
      rw [pow_add]
      exact (Nat.le_of_dvd (Nat.mul_pos hk (pow_pos (bank_pos x) s)) hd).trans
        (Nat.mul_le_mul_right _ (Nat.le_pow_clog hb _))
    unfold s t D K at ht
    unfold loss
    omega
  unfold loss
  omega

theorem nontrivial {x : Fin r → ℚ} (hx : ∃ i, 0 < x i ∧ x i < 1) : 1 < bank x := by
  obtain ⟨i,hi,hj⟩ := hx
  have hd : 1 < (x i).den := by
    by_contra! hh
    have he := (Rat.den_eq_one_iff (x i)).mp (le_antisymm hh (x i).pos)
    rw [← he] at hi hj
    have ha : (0 : ℤ) < (x i).num := by exact_mod_cast hi
    have hb : (x i).num < (1 : ℤ) := by exact_mod_cast hj
    omega
  exact hd.trans_le (Nat.le_of_dvd (bank_pos _) (divides_bank _ _))

end QGCT.Marked
