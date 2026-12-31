module

public import QGCT.Transport.Observation
public import QGCT.Masking.QueryVectorLabelSupport

/-!
# Relations on labelled pairs and their independent restrictions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
variable {I J L K : Type*} {F G : I → L}

abbrev Pairs (I : Type*) := (I → ℂ) × (I → ℂ)

/-- A label sees no nonzero entry of a vector. -/
def Vanish [Zero K] (F : I → L) (b : L) (x : I → K) :=
  ∀ i, F i = b → x i = 0

/-- Equal linear dependences on each pair of corresponding blocks. -/
def Compatible (F G : I → L) (R : Submodule ℂ (Pairs I)) :=
  ∀ z ∈ R, ∀ b, Vanish F b z.1 ↔ Vanish G b z.2

/-- This subspace permits a different element of R for each label. -/
def pieces (F G : I → L) (R : Submodule ℂ (Pairs I)) :
    Submodule ℂ (States I × States I) where
  carrier := {v | ∀ b, ∃ z ∈ R, (∀ i, F i=b → v.1 i=z.1 i) ∧ (∀ i, G i=b → v.2 i=z.2 i)}
  zero_mem' b := ⟨0,R.zero_mem,fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy b
    obtain ⟨z,hz,hf,hg⟩ := hx b
    obtain ⟨w,hw,hf',hg'⟩ := hy b
    exact ⟨z+w,R.add_mem hz hw,fun i hi => congrArg₂ (· + ·) (hf i hi) (hf' i hi),
      fun i hi => congrArg₂ (· + ·) (hg i hi) (hg' i hi)⟩
  smul_mem' := by
    intro c x hx b
    obtain ⟨z,hz,hf,hg⟩ := hx b
    exact ⟨c • z,R.smul_mem c hz,fun i hi => congrArg (c • ·) (hf i hi),
      fun i hi => congrArg (c • ·) (hg i hi)⟩

variable {R : Submodule ℂ (Pairs I)}

theorem pieces_mem (z : Pairs I) (h : z ∈ R) :
    (WithLp.toLp 2 z.1,WithLp.toLp 2 z.2) ∈ pieces F G R :=
  fun _ => ⟨z,h,fun _ _ => rfl,fun _ _ => rfl⟩

variable [Fintype I]

theorem Compatible.clean (h : Compatible F G R) : Clean (pieces F G R) := by
  constructor
  · intro u v he
    change u.val.1=v.val.1 at he
    refine Subtype.ext (Prod.ext he ?_)
    ext i
    obtain ⟨z,hz,hf,hg⟩ := u.property (G i)
    obtain ⟨w,hw,hf',hg'⟩ := v.property (G i)
    have e : Vanish F (G i) (z-w).1 := by
      intro k hk
      show z.1 k - w.1 k = 0
      rw [← hf k hk,← hf' k hk,he,sub_self]
    rw [hg i rfl,hg' i rfl]
    exact sub_eq_zero.mp ((h _ (R.sub_mem hz hw) _).mp e i rfl)
  · intro u v he
    change u.val.2=v.val.2 at he
    refine Subtype.ext (Prod.ext ?_ he)
    ext i
    obtain ⟨z,hz,hf,hg⟩ := u.property (F i)
    obtain ⟨w,hw,hf',hg'⟩ := v.property (F i)
    have e : Vanish G (F i) (z-w).2 := by
      intro k hk
      show z.2 k - w.2 k = 0
      rw [← hg k hk,← hg' k hk,he,sub_self]
    rw [hf i rfl,hf' i rfl]
    exact sub_eq_zero.mp ((h _ (R.sub_mem hz hw) _).mpr e i rfl)

theorem clean_le {T S : Submodule ℂ (States I × States I)}
    (h : Clean T) (e : S ≤ T) : Clean S := by
  exact ⟨fun x y he => Subtype.ext (congrArg (fun y : T => y.val)
    (@h.1 ⟨x,e x.property⟩ ⟨y,e y.property⟩ he)),
    fun x y he => Subtype.ext (congrArg (fun y : T => y.val)
    (@h.2 ⟨x,e x.property⟩ ⟨y,e y.property⟩ he))⟩

theorem vanish_image [Field K] {A : Matrix I I K} (h : LabelSupport F G A)
    (b : L) {x : I → K} (hx : Vanish F b x) : Vanish G b (A *ᵥ x) := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  change A i j * x j = 0
  by_cases he : A i j = 0
  · rw [he,zero_mul]
  · rw [hx j ((h i j he).trans hi),mul_zero]

theorem graph_compatible [DecidableEq I] {U : GL I ℂ} (h : LabelSupport F G U.val)
    (k : LabelSupport G F (U⁻¹).val) (hu : ∀ z ∈ R, U.val *ᵥ z.1 = z.2) :
    Compatible F G R := by
  intro z hz b
  rw [← hu z hz]
  refine ⟨fun he => vanish_image h b he,fun he => ?_⟩
  have hd := vanish_image k b he
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hd
end QGCT.Transport
