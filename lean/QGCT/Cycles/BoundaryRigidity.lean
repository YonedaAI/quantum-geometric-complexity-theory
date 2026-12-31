module

public import QGCT.Cycles.BoundaryGap

/-!
# Rigidity and a gap in the possible masses of signed tables

Below three halves of minimum mass, cancellation leaves exactly a
parity table. Each extra mark is constant or a signed copy of one
of the first distinguishing coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

theorem First.all_marginals (h : First c T) (hs : Thin c T) (ht : T⊆V) :
    Vanishes (c-replica c T) V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h₀ : V⊆T
    · rw [Subset.antisymm h₀ ht]
      intro X hx
      rw [valAt_sub,h.replicates hs hx,sub_self]
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp h₀
    have ht' := subset_erase.mpr ⟨ht,hj'⟩
    by_cases h₁ : V.erase j⊆T
    · have he : V=insert j T := by
        rw [← Subset.antisymm h₁ ht',insert_erase hj]
      rw [he]
      intro X hx
      rw [valAt_sub,h.extend hs hj' hx,sub_self]
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h₁
    obtain ⟨hne,hiV⟩ := mem_erase.mp hi
    let R := (V.erase j).erase i
    have hr : T⊆R := subset_erase.mpr ⟨ht',hi'⟩
    have hri : i∉R := notMem_erase _ _
    have hrj : j∉R := notMem_mono (erase_subset _ _) (notMem_erase _ _)
    have he : insert i R=V.erase j := insert_erase hi
    have he' : insert j R=V.erase i := by
      unfold R
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨Ne.symm hne,hj⟩)]
    have hi₀ := ih _ (erase_ssubset hj) ht'
    have hj₀ := ih _ (erase_ssubset hiV) (subset_erase.mpr ⟨ht,hi'⟩)
    rw [← he] at hi₀
    rw [← he'] at hj₀
    have hh := h.no_interaction hs hr hri hrj hne hi₀ hj₀
    rwa [he,insert_erase hj] at hh

theorem First.eq_replica (h : First c T) (hs : Thin c T) : c=replica c T := by
  have hv := h.all_marginals hs (subset_univ _)
  have he : transform (c-replica c T)=0 := by
    funext X
    have hz := hv X (subset_univ _)
    simp only [valAt,powerset_univ] at hz
    rw [transform_eq,Finset.sum_filter,hz,mul_zero]
    rfl
  have hh := congrArg transform he
  rw [involution,show transform (0 : Weights α)=0 by ext; simp [transform]] at hh
  exact sub_eq_zero.mp hh

theorem model_bound (T : Finset α) (w : Finset α → Finset α) (hb : |b|=1) :
    cost (model T w b) univ ≤ 2^T.card := by
  rw [cost,powerset_univ]
  calc
    _ ≤ ∑ Y, ∑ X∈T.powerset, (if w X=Y then (1:ℤ) else 0) := by
      apply sum_le_sum
      intro Y _
      have he := congrArg abs (model_value T w b univ Y)
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,inter_univ] at he
      rw [he]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro X _
      split <;> simp [abs_mul,hb]
    _ = _ := by rw [sum_comm];simp

theorem First.exact_cost (h : First c T) (hs : Thin c T) : cost c univ=2^T.card := by
  apply le_antisymm _ (h.cost_le (subset_univ _))
  conv => lhs; rw [h.eq_replica hs]
  exact model_bound _ _ (h.sign hs)

theorem First.groups (h : First c T) (hs : Thin c T)
    {M : Set α → Prop} (hg : Generates c M) :
    ∃ p : α → Option α, (∀ i∈T,p i=some i) ∧
      (∀ i j,p i=some j → j∈T) ∧ M=Hits T p := by
  obtain ⟨p,hp⟩ := h.parametrized hs
  refine ⟨p,hp.2.1,fun i => (hp.2.2 i).1,?_⟩
  have hm := hp.generates h.1
  rw [h.eq_replica hs] at hg
  exact funext fun S => propext ((hg S).trans (hm S).symm)

theorem First.mass_gap (h : First c T) :
    mass (transform c)=2^T.card ∨ 3*2^T.card≤2*mass (transform c) := by
  rw [← cost_all]
  by_cases hs : Thin c T
  · exact .inl (h.exact_cost hs)
  exact .inr (le_of_not_gt hs)

end Boundary

end Signed

end Switching

end QGCT.Cycles
