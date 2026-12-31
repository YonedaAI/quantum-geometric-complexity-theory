module

public import QGCT.Cycles.SignedAverage

/-!
# Optimal centering for integer profiles with single-label omissions
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Codim
variable {R T : Finset α} {a b : α → ℤ} {z : ℤ}

theorem complement_diff (R : Finset α) (a : α → ℤ) (z : ℤ) (T : Finset α) :
    gap R a z Tᶜ-gap R a z T=signed R a T := by
  rw [gap,gap,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈T <;> simp [h]

theorem complement_add (R : Finset α) (a : α → ℤ) (z : ℤ) (T : Finset α) :
    gap R a z Tᶜ+gap R a z T=2*z+∑ i∈R, a i := by
  rw [gap,gap,add_add_add_comm,← two_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i∈T <;> simp [h]

theorem paired_mass (R : Finset α) (a : α → ℤ) (z : ℤ) :
    2*mass (transform (linear R a z))=∑ T, (|gap R a z Tᶜ|+|gap R a z T|) := by
  let e : Equiv.Perm (Finset α) := ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩
  rw [linear_mass,two_mul,sum_add_distrib]
  exact congrArg (·+∑ T, |gap R a z T|) (Fintype.sum_equiv e _ _ (fun T => by
    change _=|gap R a z Tᶜᶜ|
    rw [compl_compl]))

def center (R : Finset α) : ℤ := -((R.card/2 : ℕ) : ℤ)

def canonical (R : Finset α) := linear R (fun _ => 1) (center R)

theorem paired_lower (R : Finset α) (a : α → ℤ) (z : ℤ) :
    ∑ T, |signed R a T| ≤ 2*mass (transform (linear R a z)) := by
  rw [paired_mass]
  apply sum_le_sum
  intro T _
  rw [← complement_diff R a z]
  exact abs_sub _ _

theorem paired_exact (R : Finset α) :
    2*mass (transform (canonical R))=∑ T, |signed R (fun _ => 1) T| := by
  rw [canonical,paired_mass]
  apply sum_congr rfl
  intro T _
  rw [← complement_diff R _ (center R)]
  have hh := complement_add R (fun _ => 1) (center R) T
  simp only [sum_const,nsmul_eq_mul,mul_one,center] at hh
  simp only [center,abs_eq_max_neg]
  omega

theorem optimal (R : Finset α) (ha : ∀ i∈R, a i≠0) (z : ℤ) :
    mass (transform (canonical R)) ≤ mass (transform (linear R a z)) := by
  have he := integral_mono (R:=R) (z:=0) (a:=fun _ => 1) (b:=a) (fun i hi => by
    have hn := ha i hi
    simp only [abs_eq_max_neg]
    omega)
  have ht := paired_lower R a z
  have hc := paired_exact R
  rw [integral_all] at ht hc
  have h' := mul_le_mul_of_nonneg_left he (by positivity :
    (0:ℤ) ≤ 2^(Fintype.card α-R.card))
  omega

theorem presents_covers_iff (hm : 2≤Fintype.card α) (hr : R.Nonempty) (n : ℕ) :
    Presents (covers R) n ↔ mass (transform (canonical R)) ≤ 2*(n : ℤ) := by
  rw [presents_iff]
  constructor
  · rintro ⟨c,_,hg,hc⟩
    obtain ⟨hn,he⟩ := linear_of_generates hg
    apply le_trans _ hc
    conv => rhs; rw [he]
    exact optimal R hn _
  intro h
  exact ⟨canonical R,linear_empty hm,linear_generates hr (fun _ _ => one_ne_zero),h⟩

end Codim

end Signed

end Switching

end QGCT.Cycles
