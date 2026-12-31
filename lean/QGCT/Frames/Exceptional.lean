module

public import QGCT.Frames.Complement
public import QGCT.Frames.Minor

/-!
# The two exceptional ranks are genuinely excluded in odd bit dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

variable {A : Board d} {θ : ℝ}

theorem no_line (hd : Odd d) (ht : 0 < θ) (ha : A.rank ≤ 1)
    (h : Regular A θ 1) (h' : Regular Aᵀ θ 1) : False := by
  have he (i) : widthSq A i = θ^2 := by simpa using h.width i
  have he' (j) : (∑ x, (A x j)^2) = θ^2 := by
    simpa [widthSq] using h'.width j
  have hm : mass A univ = (2:ℝ)^d * θ^2 := by
    simp only [← width_total, he, sum_const, nsmul_eq_mul, count]
  apply forbid hd ht (A:=A) 0 (by simpa using h.corr 0)
  intro j
  have hx := minor_energy ha 0 j
  rw [hm, show (∑ y, (A 0 y)^2) = θ^2 from he 0, he'] at hx
  apply mul_right_cancel₀ (show θ^2 ≠ 0 by positivity)
  linarith only [hx]

theorem excluded (hd : Odd d) (hr : r = 1 ∨ r+1 = 2^d)
    (ht : 0 < θ) (hu : θ ≤ 1) (hp : B * Real.sqrt (2^d) = θ*r) :
    optimum d r θ ∉ possible d r B := by
  rintro ⟨A, ha, hb, he⟩
  obtain ⟨hz, hl⟩ := necessary ha hb hu hp he
  have hy := regularity ha hb hp hz hl
  have ha' : Aᵀ.rank ≤ r := by rwa [rank_transpose]
  have hy' := regularity ha' (price_transpose hb) hp ((pairing_transpose A).trans hz)
    hl.transposed
  rcases hr with rfl | hr
  · exact no_line hd ht ha hy hy'
  have hu' := hl.complement ht ha
  apply no_line hd ht (A:=remainder A θ) (by omega) (hy.residual hl ha hr)
  rw [remainder_transpose]
  exact hy'.residual hl.transposed ha' hr

theorem strict (hd : Odd d) (hr : r = 1 ∨ r+1 = 2^d)
    (ht : 0 < θ) (hu : θ ≤ 1) (hp : B * Real.sqrt (2^d) = θ*r)
    {e : ℝ} (he : e ∈ possible d r B) : optimum d r θ < e := by
  have h := lower_price he hu
  have hi : credit r B θ (2^d) = r * (2*θ - θ^2) := by
    rw [credit, mul_assoc (2*(1-θ)), hp]
    ring
  rw [hi, ← mul_assoc] at h
  exact lt_of_le_of_ne (sub_le_iff_le_add'.mpr h) (fun eq => excluded hd hr ht hu hp (eq.symm ▸ he))
end QGCT.Frames
