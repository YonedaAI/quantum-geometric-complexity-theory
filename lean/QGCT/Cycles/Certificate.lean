module

public import QGCT.Cycles.WitnessTransfer
public import QGCT.TensorPricing.Bond

/-!
# Local certificates for a low rank price

A certificate consists of an admissible matrix, a right inverse, and a
factorization of the displacement through a space of dimension b. The
two matrix identities and the label condition can be tested entrywise.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

namespace Certificate

open Masking
variable {r b : ℕ} {J K : Type*}

abbrev Rect (K : Type*) (r b : ℕ) := Matrix (Fin r) (Fin b) K

variable [Field K]

def Test (P : BinaryPool (Fin n) (Fin r) J) (x : BitString n)
    (A B : Rect K r r) (U : Rect K r b) (V : Rect K b r)
    (ij : Fin r × Fin r) : Prop :=
  (A*B) ij.1 ij.2=(1 : Rect K r r) ij.1 ij.2 ∧
  (U*V) ij.1 ij.2+(1 : Rect K r r) ij.1 ij.2=A ij.1 ij.2 ∧
  (A ij.1 ij.2=0 ∨ P.source (visible x) ij.2=P.target (visible x) ij.1)

variable {M : Set (Fin n) → Prop} {P : BinaryPool (Fin n) (Fin r) J}

theorem test_lower {x : BitString n}
    {A B : Rect K r r} {U : Rect K r b} {V : Rect K b r}
    (ht : ∀ ij, Test P x A B U V ij) :
    ∃ d ∈ ranks K P (visible x), d ≤ b := by
  have hab : A*B=1 := Matrix.ext fun i j => (ht (i,j)).1
  have hu := (Matrix.isUnit_iff_isUnit_det A).mpr
    (Matrix.isUnit_det_of_right_inverse hab)
  have he : U*V+1=A := Matrix.ext fun i j => (ht (i,j)).2.1
  have hc : TensorPricing.Carries (A-1) b :=
    ⟨U,V,(sub_eq_iff_eq_add.mpr he.symm)⟩
  refine ⟨_,⟨hu.unit,?_,rfl⟩,hc.lower⟩
  intro i j hn
  exact (ht (i,j)).2.2.resolve_left hn

theorem universal_iff (hp : Realizes K P b M) (x : BitString n) :
    M (visible x) ↔ ∀ (A B : Rect K r r) (U : Rect K r b) (V : Rect K b r),
      ¬ ∀ ij, Test P x A B U V ij := by
  constructor
  · intro hm A B U V ht
    obtain ⟨d,hd,hle⟩ := test_lower ht
    have h := (hp _).2 hd
    simp only [hm,↓reduceIte] at h
    omega
  intro h
  by_contra hm
  obtain ⟨A,ha,he⟩ := (hp (visible x)).1
  simp only [hm,↓reduceIte,add_zero] at he
  have hc := TensorPricing.carries_rank (A.val-1)
  rw [he] at hc
  obtain ⟨U,V,huv⟩ := hc
  apply h A.val A.inv U V
  rintro ⟨i,j⟩
  refine ⟨congrFun (congrFun A.val_inv i) j,?_,or_iff_not_imp_left.mpr (ha i j)⟩
  exact congrFun (congrFun (sub_eq_iff_eq_add.mp huv).symm i) j

theorem base_le (hp : Realizes K P b M) : b ≤ r := by
  obtain ⟨A,_,he⟩ := (hp ∅).1
  have h := Matrix.rank_le_card_width (A.val-1)
  rw [he,Fintype.card_fin] at h
  omega

end Certificate

end Quantified

end Switching

end QGCT.Cycles
