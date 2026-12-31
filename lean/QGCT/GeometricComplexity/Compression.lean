module

public import QGCT.GeometricComplexity.Orbit

/-!
# Compressing matrix orbits to a shared bond

An equation vanishing on a GL × GL orbit vanishes on every matrix
that can be carried by a bond of dimension at most its rank. Conversely,
a target diagonal marker of greater rank has a principal minor separating
it from the Zariski closure of all compared orbits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix MvPolynomial

namespace QGCT.GeometricComplexity.Orbit

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem compress {A : Matrix I I ℂ} (h : Fintype.card J ≤ A.rank) :
    ∃ (L : Matrix J I ℂ) (R : Matrix I J ℂ), L * A * R = 1 := by
  obtain ⟨V,U,e,_,_,he⟩ := A.exists_rank_normal_form
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin A.rank) by simpa)
  let f := fun x => e.symm (Sum.inl (j x))
  refine ⟨V.submatrix f (Equiv.refl I),U.submatrix (Equiv.refl I) f,?_⟩
  have hm : V.submatrix f (Equiv.refl I) * A = (V*A).submatrix f (Equiv.refl I) :=
    submatrix_mul_equiv V A f (Equiv.refl I) (Equiv.refl I)
  rw [hm, submatrix_mul_equiv, he]
  ext x y : 1
  simp [f, Matrix.one_apply, j.injective.eq_iff]

omit [DecidableEq J] in
theorem Vanishes.product {p : Equation I} {A : Matrix I I ℂ} (h : Vanishes p A)
    (hc : Fintype.card J ≤ A.rank) (L : Matrix I J ℂ) (R : Matrix J I ℂ) :
    atMatrix (L * R) p = 0 := by
  classical
  obtain ⟨X,Y,hxy⟩ := compress hc
  have he : (L*X) * A * (Y*R) = L*R := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L X, Matrix.mul_assoc L, hxy,
      Matrix.mul_one]
  rw [← he]
  exact h.mul _ _

theorem Vanishes.smaller {p : Equation I} {A B : Matrix I I ℂ} (h : Vanishes p A)
    (hr : B.rank ≤ A.rank) : atMatrix B p = 0 := by
  obtain ⟨L,R,hf⟩ := TensorPricing.carries_rank B
  have he := h.product (J := Fin B.rank) (by simpa) L R
  rwa [← hf] at he

theorem mem_hull_of_rank {S : Set (Matrix I I ℂ)} {A B : Matrix I I ℂ}
    (h : A ∈ S) (hr : B.rank ≤ A.rank) : B ∈ hull S :=
  fun _ hp => (hp A h).smaller hr

variable {W : Type*} [Fintype W] [DecidableEq W] {d : ℕ}

theorem pointed_minor (u : W → Bool) (h : d ≤ (Phase.pointed u).rank) :
    ∃ i : Fin d ↪ Option W, atMatrix (Phase.pointed u) (minor i i) = 1 := by
  classical
  let w : Option W → ℂ := fun x => match x with
    | none => 1
    | some y => if u y then 1 else 0
  change d ≤ (diagonal w).rank at h
  rw [rank_diagonal] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card {i // w i ≠ 0} by rwa [Fintype.card_fin])
  let i : Fin d ↪ Option W := e.trans (Function.Embedding.subtype _)
  have hw (j : Fin d) : w (i j) = 1 := by
    have hn : w (i j) ≠ 0 := (e j).property
    cases ht : i j with
    | none => rfl
    | some y => simp [w,ht] at hn; simp [w,hn]
  refine ⟨i,?_⟩
  rw [at_minor]
  change ((diagonal w).submatrix i i).det = _
  rw [submatrix_diagonal _ _ i.injective, det_diagonal]
  simp [hw]

theorem pointed_outside (S : Set (Matrix (Option W) (Option W) ℂ)) (u : W → Bool) :
    Phase.pointed u ∉ hull S ↔ ∀ A ∈ S, A.rank < (Phase.pointed u).rank := by
  constructor
  · intro h A ha
    exact lt_of_not_ge fun he => h (mem_hull_of_rank ha he)
  intro h hh
  obtain ⟨i,hi⟩ := pointed_minor u le_rfl
  exact one_ne_zero (hi.symm.trans
    (hh (minor i i) fun A ha => minor_vanishes i i (h A ha)))

end QGCT.GeometricComplexity.Orbit
