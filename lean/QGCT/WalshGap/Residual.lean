module

public import QGCT.Walsh.Price
public import Mathlib.LinearAlgebra.Trace

/-!
# Near equality in the real Walsh price bound

A feasible matrix nearly attaining the rank and price bound is close in squared
Frobenius distance to a scalar multiple of a projected Walsh matrix. The same
gap controls both vectors of signed row and column averages.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators RealInnerProductSpace
open Cslib Matrix Finset QGCT.Walsh QGCT.Factorization

namespace QGCT.WalshGap

variable {d k : ℕ} {A P : Board d} {B t : ℝ}

/-- Signed average of one row against the corresponding Walsh row. -/
def row (A : Board d) (i : BitString d) : ℝ :=
  (∑ j, kernel false i j * A i j) / (2:ℝ)^d

/-- Excess squared loss above the continuous rank and price bound. -/
def gap (A : Board d) (k : ℕ) (t : ℝ) : ℝ :=
  loss A (exactMatrix false) univ - (((2:ℝ)^d)^2 - (2:ℝ)^d * k * (2*t - t^2))

theorem transpose_price (h : Budget A B) : Budget Aᵀ B := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := h
  exact ⟨S,f,y,x,fun i j => (real_inner_comm _ _).trans (hxy j i),hy,hx⟩

theorem transpose_loss (A C : Board d) : loss Aᵀ Cᵀ univ = loss A C univ := by
  simp only [loss,transpose_apply]
  rw [sum_comm]

/-- Every vector of column weights is allowed. The induced operator norm
of the entrywise product with the normalized Walsh matrix is at most B. -/
theorem weighted_price (h : Budget A B) (w : BitString d → ℝ) :
    (∑ i, (∑ j, kernel false i j * A i j * w j)^2) ≤
      (2:ℝ)^d * B^2 * ∑ j, (w j)^2 := by
  have hb := Walsh.nonnegative h
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := h
  let v (j : BitString d) := w j • y j
  have hv : (∑ j, ‖v j‖^2) ≤ (∑ j, (w j)^2)*B := by
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [show v j = w j • y j from rfl,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (hy j) (sq_nonneg _)
  calc
    _ ≤ ∑ i, B * ‖∑ j, kernel false i j • v j‖^2 := by
      refine sum_le_sum fun i _ => ?_
      let u := ∑ j, kernel false i j • v j
      have he : (∑ j, kernel false i j * A i j * w j) = ⟪x i,u⟫ := by
        simp only [u,v,inner_sum,real_inner_smul_right,hxy]
        exact sum_congr rfl fun _ _ => by ring
      rw [he,sq]
      apply (real_inner_mul_inner_self_le (x i) u).trans
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)
    _ = B * ((2:ℝ)^d * ∑ j, ‖v j‖^2) := by rw [←mul_sum,Walsh.energy]
    _ ≤ B * ((2:ℝ)^d * ((∑ j, (w j)^2) * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) hb
    _ = _ := by ring

theorem row_price (h : Budget A B) : (∑ i, (row A i)^2) ≤ B^2 := by
  have hw := weighted_price h (fun _ => 1)
  simp [BitString] at hw
  simp only [row,div_pow,←sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact hw.trans_eq (by ring)

theorem row_loss (A C : Board d) :
    (∑ i, (row A i - row C i)^2) ≤ loss A C univ / (2:ℝ)^d := by
  have hN : 0 < (2:ℝ)^d := by positivity
  simp only [row,←sub_div,←sum_sub_distrib,←mul_sub,div_pow,←sum_div]
  apply (div_le_div_iff₀ (by positivity) hN).mpr
  rw [sq,←mul_assoc (loss A C univ),mul_comm (loss A C univ)]
  apply mul_le_mul_of_nonneg_right _ hN.le
  unfold loss
  rw [sum_comm (f := fun j i => (C i j - A i j)^2),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : ∑ j : BitString d, (kernel false i j)^2 = (2:ℝ)^d := by
    simp [sq,Walsh.unit,BitString]
  have hh := sum_mul_sq_le_sq_mul_sq univ (kernel false i) (fun j => A i j - C i j)
  rw [he] at hh
  refine hh.trans_eq (congrArg (_ * ·) ?_)
  exact sum_congr rfl fun j _ => by ring

/-- Orthogonal projection onto the exact row space, including rank zero. -/
theorem project (A : Board d) :
    ∃ P : Board d, Pᵀ = P ∧ P * P = P ∧ A * P = A ∧ P.rank = A.rank := by
  let V := Aᵀ.toEuclideanLin.range
  let P : Board d := Matrix.toEuclideanLin.symm V.starProjection.toLinearMap
  have hp : P.toEuclideanLin = V.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _
  have hmul (X Y : Board d) :
      (X * Y).toEuclideanLin = X.toEuclideanLin.comp Y.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  have hr (X : Board d) : X.rank = Module.finrank ℝ X.toEuclideanLin.range :=
    X.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis
  have hs : Pᵀ = P := by
    apply Matrix.toEuclideanLin.injective
    rw [←conjTranspose_eq_transpose_of_trivial,toEuclideanLin_conjTranspose_eq_adjoint,hp]
    exact V.isSymmetricProjection_starProjection.isSymmetric.adjoint_eq
  refine ⟨P, hs, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [hmul,hp]
    exact LinearMap.ext fun x => V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)
  · have he : P * Aᵀ = Aᵀ := by
      apply Matrix.toEuclideanLin.injective
      rw [hmul,hp]
      exact LinearMap.ext fun x => V.starProjection_eq_self_iff.mpr ⟨x,rfl⟩
    simpa only [transpose_mul,transpose_transpose,hs] using congrArg Matrix.transpose he
  rw [hr,hp,Submodule.range_starProjection,←rank_transpose A,hr Aᵀ]

theorem projection_trace (hi : P * P = P) : P.trace = (P.rank : ℝ) := by
  have h : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = _
    rw [←Matrix.mulVecLin_mul,hi]
  rw [←Matrix.trace_mulVecLin_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace,Matrix.finrank_range_mulVecLin]

/-- At corank one the complementary projection has exactly rank one. -/
theorem complement (hs : Pᵀ = P) (hi : P * P = P) (hr : P.rank + 1 = 2^d) :
    (1-P)ᵀ = 1-P ∧ (1-P) * (1-P) = 1-P ∧ (1-P).rank = 1 := by
  have hc : (1-P) * (1-P) = 1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  refine ⟨by rw [transpose_sub,transpose_one,hs],hc,?_⟩
  have he := projection_trace hc
  rw [Matrix.trace_sub,Matrix.trace_one,projection_trace hi] at he
  have hcard : Fintype.card (BitString d) = P.rank + 1 := by
    simp [hr,BitString]
  rw [hcard,Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at he
  exact_mod_cast he.symm

/-- A real rank-one orthogonal projection is the outer product of a unit vector. -/
theorem rank_one (hs : Pᵀ = P) (hi : P * P = P) (hr : P.rank = 1) :
    ∃ x : BitString d → ℝ, (∑ i, (x i)^2) = 1 ∧ ∀ i j, P i j = x i * x j := by
  have ht : (∑ j, P j j) = 1 := by
    change P.trace = 1
    rw [projection_trace hi,hr,Nat.cast_one]
  obtain ⟨j,hj⟩ : ∃ j, 0 < P j j := by
    by_contra! hn
    have h := sum_nonpos (s := univ) (fun i _ => hn i)
    rw [ht] at h
    exact one_pos.not_ge h
  have hcol (i) : P.col i ∈ Submodule.span ℝ (Set.range P.col) :=
    Submodule.subset_span (Set.mem_range_self _)
  have hn : P.col j ≠ 0 := by
    intro hz
    exact hj.ne' (congrFun hz j)
  have he := eq_span_singleton_of_mem_of_finrank_eq_one
    (P.finrank_span_range_col.trans hr) (hcol j) hn
  let x (i) := P i j / Real.sqrt (P j j)
  have hx (i l) : P i l = x i * x l := by
    have hl := hcol l
    rw [he,Submodule.mem_span_singleton] at hl
    obtain ⟨a,ha⟩ := hl
    have hm (s) : a * P s j = P s l := congrFun ha s
    have hsym : P l j = P j l := congrArg (fun M : Board d => M j l) hs
    unfold x
    rw [div_mul_div_comm,←sq,Real.sq_sqrt hj.le,eq_div_iff hj.ne',hsym,←hm,←hm]
    ring
  refine ⟨x,?_,hx⟩
  rw [←ht]
  exact sum_congr rfl fun i _ => by rw [hx,sq]

theorem gram (d : ℕ) :
    (exactMatrix (d := d) false)ᵀ * exactMatrix false = (2:ℝ)^d • (1 : Board d) := by
  ext i j
  simp [Matrix.mul_apply,exactMatrix,orthogonal,Matrix.one_apply]

private theorem loss_trace (A C : Board d) :
    loss A C univ = (Cᵀ * C).trace - 2 * (Cᵀ * A).trace + mass A univ := by
  simp only [loss,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum]
  simp only [mass,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem projected_loss (hs : Pᵀ = P) (hi : P * P = P) (ha : A * P = A) (t : ℝ) :
    loss A (t • (exactMatrix false * P)) univ =
      t^2 * ((2:ℝ)^d * P.rank) - 2 * t * pairing A false univ + mass A univ := by
  let H := exactMatrix (d := d) false
  have hg : Hᵀ * H = (2:ℝ)^d • (1 : Board d) := gram d
  have hn : ((H * P)ᵀ * (H * P)).trace = (2:ℝ)^d * P.rank := by
    rw [transpose_mul,hs,←Matrix.mul_assoc,Matrix.mul_assoc P Hᵀ H,hg,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,hi,trace_smul,smul_eq_mul,projection_trace hi]
  have hc : ((H * P)ᵀ * A).trace = pairing A false univ := by
    rw [transpose_mul,hs,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,ha]
    simp only [H,exactMatrix,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      transpose_apply,Matrix.of_apply,pairing]
    rw [sum_comm]
  change loss A (t • (H * P)) univ = _
  rw [loss_trace,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,trace_smul,trace_smul,hn,hc]
  simp only [smul_eq_mul]
  ring

/-- The exact deficit splits into an approximation error, a rank deficit
and a scalar pairing deficit. This is an identity at any real scale. -/
theorem residual_identity (hs : Pᵀ = P) (hi : P * P = P) (ha : A * P = A)
    (k : ℕ) (t : ℝ) :
    gap A k t = loss A (t • (exactMatrix false * P)) univ +
      (2:ℝ)^d * t^2 * (k - (P.rank : ℝ)) +
        2 * (1-t) * ((2:ℝ)^d * k * t - pairing A false univ) := by
  have hcard : ((univ : Finset (BitString d)).card : ℝ) = (2:ℝ)^d := by simp [BitString]
  rw [gap,Walsh.expand,hcard,projected_loss hs hi ha]
  ring

theorem residual (h : Budget A B) (hk : 0 < k)
    (ht : t = min (B * Real.sqrt ((2:ℝ)^d) / k) 1)
    (hs : Pᵀ = P) (hi : P * P = P) (ha : A * P = A) :
    loss A (t • (exactMatrix false * P)) univ + (2:ℝ)^d * t^2 * (k - (P.rank : ℝ)) ≤
      gap A k t := by
  rw [residual_identity hs hi ha]
  apply le_add_of_nonneg_right
  by_cases henough : 1 ≤ B * Real.sqrt ((2:ℝ)^d) / k
  · simp [ht,min_eq_right henough]
  have hsmall := (not_le.mp henough).le
  rw [min_eq_left hsmall] at ht
  have hp := price_dual h false univ
  have hcard : ((univ : Finset (BitString d)).card : ℝ) = (2:ℝ)^d := by simp [BitString]
  rw [hcard] at hp
  have he : (2:ℝ)^d * k * t = (2:ℝ)^d * B * Real.sqrt ((2:ℝ)^d) := by
    rw [ht]
    field_simp
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (ht.le.trans hsmall)))
    (sub_nonneg.mpr hp)

theorem loss_gap (h : Budget A B) (hk : 0 < k)
    (ht : t = min (B * Real.sqrt ((2:ℝ)^d) / k) 1)
    (hs : Pᵀ = P) (hi : P * P = P) (ha : A * P = A) (hp : P.rank ≤ k) :
    loss A (t • (exactMatrix false * P)) univ ≤ gap A k t := by
  refine le_trans (le_add_of_nonneg_right ?_) (residual h hk ht hs hi ha)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hp))

theorem row_gap (h : Budget A B) (hk : 0 < k)
    (ht : t = min (B * Real.sqrt ((2:ℝ)^d) / k) 1)
    (hs : Pᵀ = P) (hi : P * P = P) (ha : A * P = A) (hp : P.rank ≤ k) :
    (∑ i, (row A i - row (t • (exactMatrix false * P)) i)^2) ≤ gap A k t / (2:ℝ)^d :=
  (row_loss _ _).trans (div_le_div_of_nonneg_right (loss_gap h hk ht hs hi ha hp)
    (by positivity))

/-- Both signed averages are compared with the same projected matrix.
No separate approximation or column-space projection is required. -/
theorem column_gap (h : Budget A B) (hk : 0 < k)
    (ht : t = min (B * Real.sqrt ((2:ℝ)^d) / k) 1)
    (hs : Pᵀ = P) (hi : P * P = P) (ha : A * P = A) (hp : P.rank ≤ k) :
    (∑ i, (row Aᵀ i - row (t • (exactMatrix false * P))ᵀ i)^2) ≤ gap A k t / (2:ℝ)^d := by
  refine le_trans (row_loss _ _) ?_
  rw [transpose_loss]
  exact div_le_div_of_nonneg_right (loss_gap h hk ht hs hi ha hp) (by positivity)

end QGCT.WalshGap
