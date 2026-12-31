module

public import QGCT.Factorization.Compression

/-!
# Joint rank and factorization bounds are equivalent to one fixed width
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {r : ℕ} {B : ℝ} {A : Matrix I J ℝ}

variable {m : ℕ} {s : I → ℝ} {t : J → ℝ}

def pad (m : ℕ) (x : Vectors (Fin r)) : Vectors (Fin (r+m)) :=
  WithLp.toLp 2 (Fin.append (fun i => x i) (fun _ => (0:ℝ)))

theorem pad_inner (m : ℕ) (x y : Vectors (Fin r)) :
    ⟪pad m x, pad m y⟫ = ⟪x,y⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, pad,
    Fin.append_left, Fin.append_right, inner_zero_left, sum_const_zero, add_zero]

theorem pad_norm (m : ℕ) (x : Vectors (Fin r)) : ‖pad m x‖^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, pad_inner]

theorem Fits.widen (h : Fits A r s t) (hm : r ≤ m) : Fits A m s t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨u,v,he,hu,hv⟩ := h
  exact ⟨fun i => pad n (u i), fun j => pad n (v j),
    fun i j => (pad_inner ..).trans (he i j), fun i => (pad_norm ..).le.trans (hu i),
    fun j => (pad_norm ..).le.trans (hv j)⟩

theorem Fits.rank [Fintype I] [Finite J] (h : Fits A r s t) : A.rank ≤ r := by
  obtain ⟨u,v,he,_,_⟩ := h
  let U : Matrix I (Fin r) ℝ := Matrix.of fun i k => u i k
  let V : Matrix (Fin r) J ℝ := Matrix.of fun k j => v j k
  have hh : A = U * V := by
    ext i j
    rw [← he, PiLp.inner_apply, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [Real.inner_apply]; rfl
  rw [hh]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin _))

theorem joint_iff [Fintype I] [Finite J] :
    A.rank ≤ r ∧ Budget A B ↔ Fits A r (fun _ => B) (fun _ => B) := by
  constructor
  · exact fun h => h.2.rank.widen h.1
  intro h
  refine ⟨h.rank,?_⟩
  obtain ⟨u,v,he,hu,hv⟩ := h
  exact ⟨Fin r, inferInstance, u, v, he, hu, hv⟩
end QGCT.Factorization
