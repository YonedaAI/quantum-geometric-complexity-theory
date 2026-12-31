module

public import QGCT.Masking.QueryMagnitudePrefix

/-!
# Multiplicity and stability of the labelled contraction

Each additional repeated pair contributes an independent translation.
For three slots the same translate has at least two disjoint sets of
representatives, up to their one common constant tuple.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n c m k : ℕ} {f g : BooleanFunction n}

theorem pair_sum (F : (Fin (c+2) → BitString n) → ℝ) :
    ∑ a, F a = ∑ x, ∑ y, ∑ z : Fin c → BitString n, F (Fin.cons x (Fin.cons y z)) := by
  let e := Fin.consEquiv (fun _ : Fin (c+2) => BitString n)
  let d := Fin.consEquiv (fun _ : Fin (c+1) => BitString n)
  rw [← Equiv.sum_comp e F,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by
    rw [← Equiv.sum_comp d (fun a => F (e (x,a))),Fintype.sum_prod_type]
    rfl

theorem equal_pair (f : BooleanFunction n) (x : BitString n) (a : Fin c → BitString n) :
    row f (c+2) (Fin.cons x (Fin.cons x a)) = row f c a := by
  funext z
  simp [row,Noise.combine]

theorem energy_pair (u : BooleanFunction n) (z : Fin m → BitString n) (f : BooleanFunction n) :
    (2:ℝ)^n * energy c k u z f ≤ energy (c+2) k u z f := by
  let F := fun a => (correlation u z (row f (c+2) a) (origin n))^(2*k)
  have h (x : BitString n) : energy c k u z f ≤
      ∑ y, ∑ a, F (Fin.cons x (Fin.cons y a)) := by
    apply le_trans _ (single_le_sum (f := fun y => ∑ a : Fin c → BitString n,
      F (Fin.cons x (Fin.cons y a))) (fun _ _ => sum_nonneg fun _ _ =>
      (even_two_mul k).pow_nonneg _) (mem_univ x))
    simp only [F,equal_pair,energy,le_refl]
  change _ ≤ ∑ a, F a
  rw [pair_sum]
  simpa only [sum_const,card_univ,rows,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
    sum_le_sum (s := univ) fun x _ => h x

theorem energy_many (l : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (f : BooleanFunction n) :
    ((2:ℝ)^n)^l * energy c k u z f ≤ energy (c+2*l) k u z f := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (energy_pair ..)

theorem energy_stable {δ : ℝ}
    (h : ∀ xs : Fin (2*k) → BitString n, |moment f xs ^ c - moment g xs ^ c| ≤ δ)
    (u : BooleanFunction n) (z : Fin m → BitString n) :
    |energy c k u z f - energy c k u z g| ≤ (m:ℝ)^(2*k) * δ := by
  rw [energy_eq,energy_eq,contract,contract,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hh : ∑ _ : Fin (2*k) → Fin m, δ = (m:ℝ)^(2*k) * δ := by
    simp
  rw [← hh]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_prod]
  simpa only [sign_abs,prod_const_one,one_mul] using h (z ∘ i)

end Coherent.Cycles

end QGCT.Masking
