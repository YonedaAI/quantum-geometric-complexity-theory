module

public import QGCT.Cycles.SignedCube

/-!
# Table pairs as integer functions on the cube

The nonzero upper sums generate exactly the subsets of marks on
which the two restricted tables differ.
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

def row (f : I → α → Bool) (x : I) := univ.filter fun a => f x a=true

def read (F : I → Finset α) (x : I) (a : α) := decide (a∈F x)

@[simp] theorem row_read (F : I → Finset α) : row (read F)=F := by
  funext x
  ext i
  simp [row,read]

def Generates (c : Weights α) (M : Set α → Prop) :=
  ∀ S, M S ↔ ∃ T : Finset α, (T:Set α) ⊆ S ∧ c T≠0

variable [Fintype I]

def hist (F : I → Finset α) (T : Finset α) : ℤ := ∑ x, if F x=T then 1 else 0

def difference (f g : I → α → Bool) : Weights α :=
  fun T => hist (row f) T - hist (row g) T

def coeffs (f g : I → α → Bool) := transform (difference f g)

theorem weighted_hist (a : Weights α) (F : I → Finset α) :
    (∑ T, a T*hist F T)=∑ i, a (F i) := by
  simp only [hist,Finset.mul_sum]
  rw [sum_comm]
  simp

theorem hist_sum (F : I → Finset α) : (∑ T, hist F T)=(Fintype.card I : ℤ) := by
  simpa using weighted_hist (fun _ => 1) F

omit [Fintype α] in
theorem hist_nonneg (F : I → Finset α) (T : Finset α) : 0≤hist F T :=
  sum_nonneg (fun _ _ => by split <;> simp)

theorem hist_transform (f : I → α → Bool) (T : Finset α) :
    transform (hist (row f)) T=(-1)^T.card * (jointCount f univ T : ℤ) := by
  rw [transform,weighted_hist,jointCount,← Finset.sum_boole,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have he : T⊆row f i ↔ ∀ a∈T, f i a=true := by
    simp [Finset.subset_iff,row]
  simp [kernel,he]

theorem coeffs_eq (f g : I → α → Bool) (T : Finset α) :
    coeffs f g T=(-1)^T.card * ((jointCount f univ T : ℤ) - jointCount g univ T) := by
  simp only [coeffs,difference,transform,mul_sub,Finset.sum_sub_distrib]
  exact congrArg₂ (·-·) (hist_transform f T) (hist_transform g T)

theorem coeffs_zero_iff (f g : I → α → Bool) (T : Finset α) :
    coeffs f g T=0 ↔ jointCount f univ T=jointCount g univ T := by
  rw [coeffs_eq,mul_eq_zero]
  simp [sub_eq_zero]

@[simp] theorem coeffs_empty (f g : I → α → Bool) : coeffs f g ∅=0 := by
  simp [coeffs_zero_iff]

theorem generates_coeffs (f g : I → α → Bool) :
    Generates (coeffs f g) (differs (tables f g)) := by
  intro S
  constructor
  · intro hd
    by_contra! hn
    apply hd
    rw [balanced_iff_counts (d:=Fintype.card I) Nat.lt_two_pow_self]
    exact fun T hT _ => (coeffs_zero_iff f g T).mp (hn T hT)
  rintro ⟨T,hT,hn⟩ hb
  exact hn ((coeffs_zero_iff f g T).mpr (count_of_balanced hb hT))

theorem difference_mass (f g : I → α → Bool) :
    mass (difference f g) ≤ 2 * (Fintype.card I : ℤ) := by
  calc
    _ ≤ ∑ T, (hist (row f) T+hist (row g) T) := by
      apply sum_le_sum
      intro T _
      have hx := hist_nonneg (row f) T
      have hy := hist_nonneg (row g) T
      unfold difference
      exact abs_le.mpr ⟨by omega,by omega⟩
    _ = _ := by rw [sum_add_distrib,hist_sum,hist_sum,two_mul]

end Signed

end Switching

end QGCT.Cycles
