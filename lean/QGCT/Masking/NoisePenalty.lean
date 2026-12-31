module

public import QGCT.Masking.NoisePeriod

/-!
# Amplifying a broken period by translated products

An invariant sign with at least one negative value has mean less
than one. While a product of translates has positive sum, appending
a suitable translate decreases that sum. With a common nonzero
period every decrease costs at least four units by parity.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n k m : ℕ} {v : BitString n} {s : BitString n → ℤ}

theorem sign_sum_four (hv : v ≠ origin n) (hp : ∀ x, s (shift v x) = s x)
    (hs : ∀ x, s x * s x = 1) :
    ∃ q : ℕ, ∑ x, s x = (2:ℤ)^n - 4*q := by
  let h : BooleanFunction n := fun x => decide (s x = -1)
  have he : pairCount h v = #{x | s x = -1} := by simp [pairCount,h,hp]
  obtain ⟨q,hq⟩ := pairCount_even h hv
  rw [he] at hq
  have hh (x) : s x = 1 - 2 * (if s x = -1 then 1 else 0) := by
    rcases (sq_eq_one_iff.mp (by rw [sq,hs] : s x ^ 2 = 1)) with h|h <;> norm_num [h]
  refine ⟨q,?_⟩
  rw [sum_congr rfl (fun x _ => hh x),sum_sub_distrib,← mul_sum,sum_boole,hq]
  simp [BitString]
  ring

theorem improve {u : BitString n → ℤ} (hu : 0 < ∑ a, u a)
    (hs : ∀ x, s x * s x = 1) (hn : ∃ x, s x ≠ 1) :
    ∃ x, ∑ a, s (shift a x) * u a < ∑ a, u a := by
  have he : ∑ x, s x < ∑ _ : BitString n, (1:ℤ) := by
    refine sum_lt_sum (fun x _ => ?_) ?_
    · rcases (sq_eq_one_iff.mp (by rw [sq,hs] : s x ^ 2 = 1)) with h|h <;> omega
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,mem_univ _,?_⟩
    rcases (sq_eq_one_iff.mp (by rw [sq,hs] : s x ^ 2 = 1)) with h|h <;> omega
  have hh (a : BitString n) : ∑ x, s (shift a x) = ∑ x, s x :=
    Equiv.sum_comp (translate a) _
  by_contra! h
  have hle := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_comm (f := fun x a => s (shift a x) * u a)] at hle
  simp only [← sum_mul,hh,← mul_sum] at hle
  apply (mul_lt_mul_of_pos_right he hu).not_ge
  simpa using hle

def experiment (s : BitString n → ℤ) (xs : Fin m → BitString n) (a : BitString n) : ℤ :=
  ∏ i, s (shift a (xs i))

theorem experiment_sum (hv : v ≠ origin n) (hp : ∀ x, s (shift v x) = s x)
    (hs : ∀ x, s x * s x = 1) (xs : Fin m → BitString n) :
    ∃ q : ℕ, ∑ a, experiment s xs a = (2:ℤ)^n - 4*q := by
  apply sign_sum_four hv
  · intro a
    simp only [experiment,← shift_assoc,hp]
  intro a
  simp [experiment,← prod_mul_distrib,hs]

theorem amplify (hv : v ≠ origin n) (hp : ∀ x, s (shift v x) = s x)
    (hs : ∀ x, s x * s x = 1) (hn : ∃ x, s x ≠ 1) (hk : 4*k ≤ 2^n) :
    ∃ m ≤ k, ∃ xs : Fin m → BitString n, ∑ a, experiment s xs a ≤ (2:ℤ)^n - 4*k := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,fun _ => origin n,?_⟩
    simp [experiment,BitString]
  | succ k ih =>
    obtain ⟨m,hm,xs,hx⟩ := ih (by omega)
    by_cases h : 0 < ∑ a, experiment s xs a
    · obtain ⟨x,he⟩ := improve h hs hn
      let ys : Fin (m+1) → BitString n := Fin.cons x xs
      have hh (a) : experiment s ys a = s (shift a x) * experiment s xs a := by
        simp [ys,experiment,Fin.prod_univ_succ]
      obtain ⟨p,he₁⟩ := experiment_sum hv hp hs xs
      obtain ⟨q,he₂⟩ := experiment_sum hv hp hs ys
      refine ⟨m+1,by omega,ys,?_⟩
      simp only [hh] at he₂ ⊢
      push_cast
      omega
    refine ⟨m,by omega,xs,?_⟩
    have ht : 4*((k+1:ℕ):ℤ) ≤ (2:ℤ)^n := by exact_mod_cast hk
    omega

end Noise

end QGCT.Masking
