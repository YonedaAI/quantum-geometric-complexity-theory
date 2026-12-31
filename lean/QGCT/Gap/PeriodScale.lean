module

public import QGCT.Gap.PeriodBasis

/-!
# An integral scaling from the selected determinant

For an integral matrix and integral right hand side,
multiplication by the absolute determinant clears every
coordinate of a nonnegative solution. This works for the
transpose at exactly the same scale.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

def Cleared (m : ℕ) (x : ℝ) := ∃ z : ℕ, (z:ℝ) = m*x

theorem cast_abs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem cast_det (P : Matrix κ κ ℤ) :
    (P.det:ℝ) = (P.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det P

theorem adj (P : Matrix κ κ ℤ) (u : κ → ℤ)
    (he : P.map (Int.castRingHom ℝ) *ᵥ x = (Int.castRingHom ℝ) ∘ u) (j : κ) :
    (((P.adjugate *ᵥ u) j:ℤ) : ℝ) = (P.det:ℝ)*x j := by
  let f := Int.castRingHom ℝ
  have h := f.map_mulVec P.adjugate u j
  have hg : P.adjugate.map f = (P.map f).adjugate := f.map_adjugate P
  rw [hg,← he,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul] at h
  rw [cast_det]
  exact h

def integral (x : ℝ) := ∃ z : ℤ, (z:ℝ) = x

theorem clear (P : Matrix κ κ ℤ) (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, integral ((P.map (Int.castRingHom ℝ) *ᵥ x) j)) :
    ∀ j, Cleared P.det.natAbs (x j) := by
  choose u hu using h
  have he : P.map (Int.castRingHom ℝ) *ᵥ x = (Int.castRingHom ℝ) ∘ u :=
    funext fun j => (hu j).symm
  intro j
  exact ⟨((P.adjugate *ᵥ u) j).natAbs,by rw [cast_abs,adj P u he,abs_mul,abs_of_nonneg (hx j),
    cast_abs]⟩

variable {c : κ → ℝ} {y : ι → ℝ}

theorem Pairing.scale (h : Pairing A d c x y) (ha : Separates A)
    (hm : ∀ i j, integral (A i j)) (hd : ∀ i, integral (d i)) (hc : ∀ j, integral (c j))
    (hp : ∀ z, Feasible A d z → ∀ j, 0 ≤ z j)
    (B : ℕ) (hb : ∀ f : κ ↪ ι, (selected A f).det^2 ≤ (B:ℝ)) :
    ∃ m : ℕ, 0 < m ∧ m^2 ≤ B ∧ ∃ z w, Pairing A d c z w ∧
      (∀ j, Cleared m (z j)) ∧ (∀ i, Cleared m (w i)) ∧
      tight A d x ⊆ tight A d z ∧ live w ⊆ live y := by
  obtain ⟨z,w,f,hw,hn,hx,hy,hr,hs,hl⟩ := h.basis ha
  choose U hU using hm
  let P : Matrix κ κ ℤ := Matrix.of fun j => U (f j)
  have he : P.map (Int.castRingHom ℝ) = selected A f := by
    ext i j
    exact hU _ _
  have hg : (P.det:ℝ) = (selected A f).det := by rw [cast_det,he]
  refine ⟨P.det.natAbs,?_,?_,z,w,hw,?_,?_,hs,hl⟩
  · exact Int.natAbs_pos.mpr fun h₀ => hn (by rw [← hg,h₀,Int.cast_zero])
  · have ht := hb f
    rw [← hg,← sq_abs,← cast_abs] at ht
    exact_mod_cast ht
  · apply clear P (hp _ hw.feasible)
    rw [he,hx]
    exact fun j => hd (f j)
  intro i
  rcases eq_or_ne (w i) 0 with h₀|h₀
  · exact ⟨0,by simp [h₀]⟩
  obtain ⟨j,rfl⟩ := hr _ h₀
  have ht : ∀ j, Cleared Pᵀ.det.natAbs ((w ∘ f) j) := by
    apply clear (x:=w ∘ f) Pᵀ (fun i => hw.pos _)
    rw [Matrix.transpose_map,he,hy]
    exact hc
  rw [Matrix.det_transpose] at ht
  exact ht j

end QGCT.Gap.Cover.Determinants
