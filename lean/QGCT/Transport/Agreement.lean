module

public import QGCT.Transport.Profile

/-!
# Rank tolerances and exact restrictions to a large subspace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
variable {I J K Ω : Type*} [Fintype I] [Field K]

/-- Columns range over all vectors of the given space. There is no need to
fix, or compute, a basis. -/
def frame (W : Submodule K (I → K)) : Matrix I W K :=
  Matrix.of fun i x => x.val i

theorem frame_eq (A P : Matrix J I K) (W : Submodule K (I → K)) :
    A * frame W = P * frame W ↔ W ≤ LinearMap.ker (A-P).mulVecLin := by
  constructor
  · intro h x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]
    exact congrArg (fun T : Matrix J W K => T.col ⟨x,hx⟩) h
  · intro h
    ext i x
    have e := h x.property
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at e
    exact congrFun e i

theorem rank_witness (A P : Matrix J I K) (r : ℕ) :
    (A-P).rank ≤ r ↔ ∃ W : Submodule K (I → K),
      Fintype.card I ≤ r + finrank K W ∧ A * frame W = P * frame W := by
  have hd := LinearMap.finrank_range_add_finrank_ker (A-P).mulVecLin
  rw [finrank_range_mulVecLin, finrank_pi] at hd
  constructor
  · intro h
    exact ⟨LinearMap.ker (A-P).mulVecLin,by omega,(frame_eq _ _ _).mpr le_rfl⟩
  · rintro ⟨W,hw,he⟩
    have hu := Submodule.finrank_mono ((frame_eq _ _ _).mp he)
    omega

variable {Λ : Type*} [Fintype J]

/-- A single column family for arbitrarily many rank requirements. -/
def bundle (S : Λ → Matrix I J K) (W : Λ → Submodule K (J → K)) :
    Matrix I (Σ a, W a) K := Matrix.of fun i y => (S y.1 * frame (W y.1)) i y.2

theorem bundle_eq (U : Matrix I I K) (S P : Λ → Matrix I J K)
    (W : Λ → Submodule K (J → K)) :
    U * bundle S W = bundle P W ↔ ∀ a, (U * S a) * frame (W a) = P a * frame (W a) := by
  simp_rw [Matrix.mul_assoc]
  constructor
  · intro e a
    ext i x
    exact congrArg (fun T : Matrix I (Σ a, W a) K => T i ⟨a,x⟩) e
  · intro e
    ext i ⟨a,x⟩
    exact congrArg (fun T : Matrix I (W a) K => T i x) (e a)

theorem family_witness (U : Matrix I I K) (S P : Λ → Matrix I J K) (r : Λ → ℕ) :
    (∀ a, (U * S a - P a).rank ≤ r a) ↔ ∃ W : Λ → Submodule K (J → K),
      (∀ a, Fintype.card J ≤ r a + finrank K (W a)) ∧ U * bundle S W = bundle P W := by
  constructor
  · intro h
    choose W hw he using fun a => (rank_witness _ _ _).mp (h a)
    exact ⟨W,hw,(bundle_eq _ _ _ _).mpr he⟩
  · rintro ⟨W,hw,he⟩ a
    exact (rank_witness _ _ _).mpr ⟨W a,hw a,(bundle_eq _ _ _ _).mp he a⟩
end QGCT.Transport
