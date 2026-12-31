module

public import QGCT.Masking.QueryWitness

/-!
# One-sided query capability is a linear span comparison

The complete input feature vector is indexed by all address subsets
up to the query budget. An alternative is detectable exactly when its
feature vector escapes the span of the forbidden class.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Witness

open Fingerprint

variable {n t : ℕ} {x : BooleanFunction n} {F G : Finset (BooleanFunction n)}
    {p : BooleanFunction n → ℂ}

def column (t : ℕ) (x : BooleanFunction n) : masks n t → ℂ := fun S => character x S.val

def space (F : Finset (BooleanFunction n)) (t : ℕ) :=
  Submodule.span ℂ (Set.range fun f : F => column t f.val)

theorem member (hx : x ∈ F) : column t x ∈ space F t :=
  Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩

theorem evaluate (L : (masks n t → ℂ) →ₗ[ℂ] ℂ) :
    Expansion t (fun f => L (column t f)) := by
  have he (f : BooleanFunction n) : column t f =
      ∑ i : masks n t, column t f i • Pi.single i (1:ℂ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simp_rw [fun f => congrArg L (he f),map_sum]
  apply Expansion.sum
  intro i
  apply Expansion.supported _ i.val (mem_filter.mp i.property).2
  intro f g hfg
  have hc : column t f i = column t g i := prod_congr rfl fun j hj =>
    congrArg QGCT.Langlands.Arithmetic.phaseSign (hfg j hj)
  rw [hc]

theorem expanded_linear (hp : Expansion t p) :
    ∃ L : (masks n t → ℂ) →ₗ[ℂ] ℂ, ∀ f : BooleanFunction n,
      L (column t f) = (2:ℂ)^Fintype.card (BitString n) * p f := by
  let L : (masks n t → ℂ) →ₗ[ℂ] ℂ :=
    ∑ i : masks n t, Fourier p i.val • LinearMap.proj i
  refine ⟨L,fun f => ?_⟩
  rw [← hp.invert f,← sum_coe_sort (masks n t)]
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem possible_iff_outside : Possible F x t ↔ column t x ∉ space F t := by
  rw [possible_iff]
  constructor
  · rintro ⟨p,hp,hx,hf⟩
    obtain ⟨L,hL⟩ := expanded_linear hp
    have he : space F t ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,hL,hf _ f.property,mul_zero]
    intro h
    have hh := LinearMap.mem_ker.mp (he h)
    rw [hL] at hh
    exact mul_ne_zero (by norm_num) hx hh
  intro h
  obtain ⟨L,hx,hL⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨_,evaluate L,hx,fun f hf => LinearMap.mem_ker.mp (hL (member hf))⟩

theorem space_le_iff (F G : Finset (BooleanFunction n)) (t : ℕ) :
    space G t ≤ space F t ↔ ∀ x ∈ G, ¬ Possible F x t := by
  simp only [possible_iff_outside,not_not]
  refine ⟨fun h x hx => h (member hx),fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x x.property

theorem space_mono (h : F ⊆ G) : space F t ≤ space G t := by
  rw [space_le_iff]
  exact fun x hx hp => possible_iff_outside.mp hp (member (h hx))

theorem strict_iff (h : F ⊆ G) :
    space F t < space G t ↔ ∃ x ∈ G, Possible F x t := by
  simp only [lt_iff_le_not_ge,space_mono h,true_and,space_le_iff]
  push Not
  rfl

end Coherent.Witness

end QGCT.Masking
