module

public import QGCT.Periodic.FiveModel

/-!
# The exact answer for every family of alphabets at length five
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

def models (n r : ℕ) (t : ℕ → ℤ) : Prop :=
  ∃ U : GL (Fin r) ℂ, U ^ n = 1 ∧
    ∀ d : ℕ, 0 < d → d ≤ 5 → (U ^ d).val.trace = (t d : ℂ)

variable {A : Type*} [Fintype A] (x : A → ℕ)

def totals (d : ℕ) : ℤ := ∑ i, ((x i ^ d : ℕ) : ℤ)

def optimum : ℕ := (∑ i, reduced (x i) 0).toNat

theorem attains : models 60 (optimum x) (totals x) ∧
    ((optimum x : ℕ) : ℤ) = ∑ i, reduced (x i) 0 := by
  have ht := Realizes.sum (fun i => reduced_exists (x i))
  obtain ⟨r,U,hr,hu,he⟩ := ht.matrix (by decide)
  have heq : optimum x = r := by rw [optimum,← hr,Int.toNat_natCast]
  rw [heq]
  refine ⟨⟨U,hu,fun d hd hl => ?_⟩,hr⟩
  simpa only [totals, reduced_window _ hd hl] using he d

theorem formula :
    3 * (optimum x : ℤ) =
      -5 * totals x 1 + 2 * totals x 3 + 3 * totals x 4 + 3 * totals x 5 := by
  rw [(attains x).2]
  unfold totals
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simpa only [pow_one] using (reduced_table (x i)).1

theorem optimal :
    IsLeast {r | ∃ n : ℕ, 0 < n ∧ models n r (totals x)} (optimum x) := by
  refine ⟨⟨60,by decide,(attains x).1⟩,?_⟩
  rintro r ⟨n,hn,U,hu,ht⟩
  have hv : U.val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val,hu,Units.val_one]
  have he := five_bound hn.ne' hv (fun d => (totals x d : ℚ)) fun d hd hl => by
    rw [← Units.val_pow_eq_pow_val,ht d hd hl]
    simp
  rw [Fintype.card_fin] at he
  have h : -5 * totals x 1 + 2 * totals x 3 + 3 * totals x 4 + 3 * totals x 5 ≤
      3 * (r : ℤ) := by exact_mod_cast he
  rw [← formula] at h
  omega

theorem binary_minimum :
    IsLeast {r | ∃ n : ℕ, 0 < n ∧ ∃ U : GL (Fin r) ℂ, U ^ n = 1 ∧ BinaryTrace U.val} 50 := by
  let x : Unit → ℕ := fun _ => 2
  have he : optimum x = 50 := by
    have h := formula x
    norm_num [totals] at h
    omega
  rw [← he]
  convert optimal x using 1
  ext r
  simp [models,BinaryTrace,x,totals,Units.val_pow_eq_pow_val,Nat.succ_le_iff]

end QGCT.Periodic
