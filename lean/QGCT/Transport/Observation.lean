module

public import QGCT.Transport.Profile
public import QGCT.Transport.Extension

/-!
# Observable pairs and finite extension to invertible intertwiners
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
variable {I J Ω : Type*} [Fintype I] [DecidableEq I]
variable {X Y : Ω → Matrix I I ℂ} {S P : Matrix I J ℂ}

abbrev States (I : Type*) := EuclideanSpace ℂ I

def columns (S : Matrix I J ℂ) (j : J) : States I := WithLp.toLp 2 (S.col j)

def action (X : Ω → Matrix I I ℂ) (i : Ω) : Module.End ℂ (States I) :=
  (X i).toEuclideanLin

theorem columns_mul (A : Matrix I I ℂ) (S : Matrix I J ℂ) (j : J) :
    columns (A*S) j = A.toEuclideanLin (columns S j) := rfl

theorem image_iff (A : Matrix I I ℂ) :
    A * S = P ↔ ∀ j, A.toEuclideanLin (columns S j) = columns P j := by
  constructor
  · rintro rfl j
    exact (columns_mul _ _ _).symm
  · intro h
    ext i j
    exact congrArg (fun z : States I => z i) (h j)

theorem intertwines_iff (A : Matrix I I ℂ) :
    Intertwines X Y A ↔ ∀ i v, A.toEuclideanLin (action X i v) =
      action Y i (A.toEuclideanLin v) := by
  have ma (A B : Matrix I I ℂ) : (A*B).toEuclideanLin =
      A.toEuclideanLin.comp B.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  constructor
  · intro h i v
    have e := congrArg toEuclideanLin (h i)
    rw [ma,ma] at e
    exact LinearMap.congr_fun e v
  · intro h i
    apply toEuclideanLin.injective
    rw [ma,ma]
    exact LinearMap.ext (h i)

def observed (X Y : Ω → Matrix I I ℂ) (S P : Matrix I J ℂ) (t : ℕ) :=
  reach (action X) (action Y) (columns S) (columns P) t

theorem reaches_graph {A : Matrix I I ℂ} (h : Intertwines X Y A) (hs : A*S=P) (t : ℕ) :
    observed X Y S P t ≤ A.toEuclideanLin.graph := by
  apply reach_le
  · intro i v hv
    change action Y i v.2 = A.toEuclideanLin (action X i v.1)
    rw [(intertwines_iff _).mp h i,show v.2 = A.toEuclideanLin v.1 from hv]
  · intro j
    exact ((image_iff _).mp hs j).symm

theorem observed_clean {U : GL I ℂ} (hu : Intertwines X Y U.val) (hs : U.val*S=P) (t : ℕ) :
    Clean (observed X Y S P t) := by
  have he (v : observed X Y S P t) : v.val.2 = U.val.toEuclideanLin v.val.1 :=
    reaches_graph hu hs t v.property
  have hi : Function.Injective U.val.toEuclideanLin := by
    intro x y h
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr U.isUnit
    have e : U.val *ᵥ x.ofLp = U.val *ᵥ y.ofLp := congrArg WithLp.ofLp h
    exact congrArg (WithLp.toLp 2) (hinj e)
  constructor
  · intro u v h
    change u.val.1 = v.val.1 at h
    exact Subtype.ext (Prod.ext h (by rw [he, he, h]))
  · intro u v h
    change u.val.2 = v.val.2 at h
    exact Subtype.ext (Prod.ext (hi (by rw [← he, ← he, h])) h)

theorem orbit_criterion {R : GL I ℂ} (hR : Intertwines X Y R.val)
    (hX : StarClosed (action X)) (hY : StarClosed (action Y))
    (S P : Matrix I J ℂ) :
    (∃ U : GL I ℂ, Intertwines X Y U.val ∧ U.val*S=P) ↔
      Clean (observed X Y S P (Fintype.card I)) := by
  constructor
  · rintro ⟨U,hu,hs⟩
    exact observed_clean hu hs _
  · intro hc
    let D := Fintype.card I
    have hd : finrank ℂ (States I) ≤ D := by simp [States,D]
    obtain ⟨⟨A,ha,hf⟩,⟨B,hb,hg⟩⟩ := two_maps hX hY (closed_at hd hc) hc
    apply (prescribe hR S P).mpr
    constructor
    · refine ⟨toEuclideanLin.symm A, (intertwines_iff _).mpr ?_, (image_iff _).mpr ?_⟩
      · rw [LinearEquiv.apply_symm_apply]
        exact ha
      · rw [LinearEquiv.apply_symm_apply]
        intro j
        exact hf ⟨_,reach_contains _ _ _ _ D j⟩
    · refine ⟨toEuclideanLin.symm B, (intertwines_iff _).mpr ?_, (image_iff _).mpr ?_⟩
      · rw [LinearEquiv.apply_symm_apply]
        exact hb
      · rw [LinearEquiv.apply_symm_apply]
        intro j
        exact hg ⟨_,reach_contains _ _ _ _ D j⟩
end QGCT.Transport
